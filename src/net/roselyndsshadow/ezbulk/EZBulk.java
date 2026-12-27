package net.roselyndsshadow.ezbulk;

import com.wurmonline.client.game.inventory.InventoryMetaItem;
import com.wurmonline.client.renderer.gui.HeadsUpDisplay;
import com.wurmonline.client.renderer.gui.InventoryListComponent;
import com.wurmonline.client.renderer.gui.InventoryWindow;
import com.wurmonline.client.renderer.gui.WurmComponent;
import com.wurmonline.shared.constants.PlayerAction;
import org.gotti.wurmunlimited.modloader.classhooks.HookManager;
import org.gotti.wurmunlimited.modloader.interfaces.Initable;
import org.gotti.wurmunlimited.modloader.interfaces.PreInitable;
import org.gotti.wurmunlimited.modloader.interfaces.WurmClientMod;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileWriter;
import java.util.Properties;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.time.LocalDateTime;
import java.time.format.DateTimeFormatter;
import java.util.ArrayList;
import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Set;
import java.util.List;
import java.util.Map;
import java.util.logging.Logger;

public class EZBulk implements WurmClientMod, Initable, PreInitable {

    private static final Logger logger = Logger.getLogger(EZBulk.class.getName());
    public static final String VERSION = "1.6.5";

    public static HeadsUpDisplay hud;

    private static boolean debug = false;
    /** When true, logs / wood scrap / sprouts match by material like ore. Off = all woods together. */
    private static boolean selectiveWood = false;
    private static boolean selectiveWoodScrap = false;
    private static boolean selectiveSprout = false;
    /** When true (default), all meat types move together. Off = only that animal's meat. */
    private static boolean allMeat = true;
    private static final java.util.Set<Integer> containerTypes = new java.util.HashSet<Integer>();

    // The outer drag and the nested inventory/connection hooks describe one
    // player action. Keep that context only for the duration of the drop.
    private static final class PlayerDrop {
        final Object node;
        final boolean shift = isShiftDown();
        final boolean ctrl = isCtrlDown();
        boolean captured;

        PlayerDrop(Object node) {
            this.node = node;
        }
    }

    // Snapshot the exact rows at drop time. A waiting request holds no UI
    // components or item objects that can go stale while another move runs.
    private static final class TransferRequest {
        final long sourceId;
        final long destId;
        final long[] ids;
        final boolean manual;
        final boolean shift;
        final boolean whole;

        TransferRequest(long sourceId, long destId, long[] ids, boolean manual, boolean shift, boolean whole) {
            this.sourceId = sourceId;
            this.destId = destId;
            this.ids = ids;
            this.manual = manual;
            this.shift = shift;
            this.whole = whole;
        }
    }

    private static PlayerDrop playerDrop;
    private static final Deque<TransferRequest> requests = new ArrayDeque<TransferRequest>();
    private static TransferRequest current;
    private static boolean rescanEnabled;
    // Wurm can acknowledge a move before all open inventories refresh.
    private static final Map<Long, Set<Long>> retiredBySource = new HashMap<Long, Set<Long>>();
    private static boolean isMoving = false;
    private static Object lastDragNode = null;
    private static long[] lastDropSourceIds = new long[0];
    private static InventoryMetaItem pendingSource = null;
    private static final List<Long> moveQueue = new ArrayList<Long>();
    private static final Map<Long, Integer> retryCount = new HashMap<Long, Integer>();
    private static int moveQueueIndex = 0;
    private static long lastSentId = 0L;
    // One outstanding server question, at most two move starts per second.
    // "Already busy" slows the whole queue, including different stacks.
    private static final int MAX_RETRIES = 3;
    private static final long MIN_MOVE_INTERVAL_MS = 500L;
    private static final long STEP_GAP_MS = 50L;
    private static long nextMoveAllowedMs;
    private static int busyReplies;
    private static boolean selectedMax;
    // Only World.tick dispatches moves. Each phase has a single deadline, so
    // a completed or cancelled step cannot leave a timer behind.
    private enum MovePhase { IDLE, WAITING_FOR_PROMPT, MANUAL, WAITING_FOR_RESULT, SELECTED, MOVING, NEXT }
    private static MovePhase phase = MovePhase.IDLE;
    private static long deadlineMs;
    private static final long REPLY_TIMEOUT_MS = 11000L;
    private static final long SELECTION_GRACE_MS = 1000L;
    private static final long RESCAN_GAP_MS = 250L;
    private static boolean tickSeen;
    private static Object pendingAmountWindow;
    private static boolean dragShift;
    private static boolean dragCtrl;
    private static long nextSourceCheckMs;
    private static int rescanPass = 0;
    private static final int MAX_RESCAN_PASSES = 20;
    private static long lastPlayerTarget = -1L;
    private static long lastPlayerArg1 = -1L;
    private static long lastPlayerArg2 = -1L;
    private static InventoryMetaItem lastShiftSource = null;
    private static long lastShiftDestId = -1L;
    // Only a modified player drag owns the next amount prompt. Unmodified
    // drags and moves initiated by other mods stay under their own control.
    private static boolean leaveNextTransferQuestionManual = false;
    /** Human modified drag armed the next transfer question for EZBulk auto-answer.
     *  Programmatic transfers (bots, other mods) leave both flags false and are untouched. */
    private static boolean autoNextTransferQuestion = false;

    /** Persistent single on-screen busy indicator (refreshed in-place, never spammed). */
    private static Object busyOnScreenMessage = null;
    private static boolean busyMessageWanted = false;

    // ==================== LOGGING ====================
    private static void clearAndLog(String message) {
        if (!debug) return;
        writeLog(message, false);
    }

    private static void log(String message) {
        if (!debug) return;
        writeLog(message, true);
    }

    private static void debugLog(String message) {
        log(message);
    }

    private static void writeLog(String message, boolean append) {
        try {
            FileWriter writer = new FileWriter("EZBulk_Log.txt", append);
            String time = LocalDateTime.now().format(DateTimeFormatter.ofPattern("HH:mm:ss"));
            writer.write("[" + time + "] " + message + System.lineSeparator());
            writer.close();
        } catch (Exception ignored) {}
    }

    // ==================== MODIFIERS ====================
    private static boolean keyDown(String field) {
        try {
            Class<?> kb = Class.forName("org.lwjgl.input.Keyboard");
            Method isKeyDown = kb.getMethod("isKeyDown", int.class);
            int code = kb.getField(field).getInt(null);
            return (Boolean) isKeyDown.invoke(null, code);
        } catch (Exception e) {
            return false;
        }
    }

    private static boolean isShiftDown() {
        return keyDown("KEY_LSHIFT") || keyDown("KEY_RSHIFT");
    }

    private static boolean isCtrlDown() {
        return keyDown("KEY_LCONTROL") || keyDown("KEY_RCONTROL")
                || keyDown("KEY_LCTRL") || keyDown("KEY_RCTRL");
    }

    /** Called from the actual drag/drop hook, before vanilla creates its question. */
    private static void recordPlayerDragQuestionPolicy() {
        if (transferActive()) return;
        lastShiftSource = null;
        lastShiftDestId = -1L;
        lastDragNode = null;
        lastDropSourceIds = new long[0];
        dragShift = playerDrop != null ? playerDrop.shift : isShiftDown();
        dragCtrl = playerDrop != null ? playerDrop.ctrl : isCtrlDown();
        if (dragShift || dragCtrl) {
            // Human Ctrl / Shift / Ctrl+Shift drag: EZBulk owns the next question.
            leaveNextTransferQuestionManual = false;
            autoNextTransferQuestion = true;
            log("drag policy: modified HUMAN drag -> AUTO answer NEXT transfer question");
        } else {
            // Human plain drag: exactly the next amount question belongs to the player.
            leaveNextTransferQuestionManual = true;
            autoNextTransferQuestion = false;
            log("drag policy: plain HUMAN drag -> leave NEXT transfer question manual");
        }
    }

    private static boolean isVanillaStopCommand(String cmd) {
        if (cmd == null) return false;
        String c = cmd.trim();
        if (c.startsWith("/")) c = c.substring(1);
        int space = c.indexOf(' ');
        if (space > 0) c = c.substring(0, space);
        return c.equalsIgnoreCase("STOP_OR_MAIN_MENU")
                || c.equalsIgnoreCase("MAIN_MENU")
                || c.equalsIgnoreCase("STOP")
                || c.equalsIgnoreCase("stop_or_main_menu");
    }

    private static boolean isMainMenuShowing() {
        if (hud == null) return false;
        try {
            Object menu = getFieldValue(hud, "mainMenu");
            if (menu == null) return false;
            Object vis = getFieldValue(menu, "visible");
            if (vis instanceof Boolean && ((Boolean) vis).booleanValue()) return true;
            try {
                Method m = menu.getClass().getMethod("isVisible");
                Object r = m.invoke(menu);
                if (r instanceof Boolean && ((Boolean) r).booleanValue()) return true;
            } catch (Exception ignored) {}
        } catch (Exception ignored) {}
        return false;
    }

    private static void abortIfEscape() {
        if (!transferActive()) return;
        boolean esc = keyDown("KEY_ESCAPE");
        boolean menu = isMainMenuShowing();
        if (!esc && !menu) return;
        abortQueue(menu ? "main menu opened" : "KEY_ESCAPE / STOP_OR_MAIN_MENU");
    }

    // ==================== REFLECTION HELPERS ====================
    private static Object getFieldValue(Object obj, String name) {
        if (obj == null) return null;
        Class<?> cls = obj.getClass();
        while (cls != null && cls != Object.class) {
            try {
                Field f = cls.getDeclaredField(name);
                f.setAccessible(true);
                return f.get(obj);
            } catch (Exception ignored) {}
            cls = cls.getSuperclass();
        }
        return null;
    }

    private static Object invokeNoArg(Object obj, String name) {
        return invokeMethod(obj, name, new Class<?>[0], new Object[0]);
    }

    private static Object invokeMethod(Object obj, String name, Class<?>[] types, Object[] args) {
        if (obj == null) return null;
        Class<?> cls = obj.getClass();
        while (cls != null && cls != Object.class) {
            try {
                Method m = cls.getDeclaredMethod(name, types);
                m.setAccessible(true);
                return m.invoke(obj, args);
            } catch (Exception ignored) {}
            cls = cls.getSuperclass();
        }
        try {
            Method m = obj.getClass().getMethod(name, types);
            return m.invoke(obj, args);
        } catch (Exception ignored) {}
        return null;
    }

    private static long invokeDroppedOnTargetId(InventoryListComponent list, int x, int y) {
        Object res = invokeMethod(list, "getDroppedOnTargetId",
                new Class<?>[] { int.class, int.class },
                new Object[] { x, y });
        if (res instanceof Long) return (Long) res;
        if (res instanceof Integer) return ((Integer) res).longValue();
        return -1L;
    }

    // ==================== NAME / TYPE HELPERS ====================
    private static String stripQty(String name) {
        if (name == null) return "";
        name = name.toLowerCase().trim();
        int paren = name.lastIndexOf('(');
        if (paren > 0) name = name.substring(0, paren).trim();
        return name;
    }

    private static String safeName(InventoryMetaItem item, String method) {
        Object v = invokeNoArg(item, method);
        return v instanceof String ? stripQty((String) v) : "";
    }

    private static int materialId(InventoryMetaItem item) {
        if (item == null) return 0;
        Object id = invokeNoArg(item, "getMaterialId");
        if (id == null) id = invokeNoArg(item, "getMaterial");
        if (id instanceof Byte) return (Byte) id;
        if (id instanceof Short) return (Short) id;
        if (id instanceof Integer) return (Integer) id;
        return 0;
    }

    private static String materialName(InventoryMetaItem item) {
        int mat = materialId(item);
        if (mat <= 0) return "";
        try {
            Class<?> util = Class.forName("com.wurmonline.shared.util.MaterialUtilities");
            Object name = util.getMethod("getMaterialString", byte.class).invoke(null, (byte) mat);
            if (name instanceof String && !((String) name).isEmpty()
                    && !((String) name).equalsIgnoreCase("unknown")) {
                return ((String) name).toLowerCase().trim();
            }
        } catch (Exception ignored) {}
        return "";
    }

    private static String typeName(InventoryMetaItem item) {
        if (item == null) return "";
        String base = stripQty(item.getBaseName());
        if (base.isEmpty()) base = stripQty(item.getDisplayName());
        int comma = base.indexOf(',');
        if (comma > 0) base = base.substring(0, comma).trim();
        return base;
    }

    /**
     * Commodity key = type + material id. Custom names cannot merge gold with iron.
     */
    private static String coreName(InventoryMetaItem item) {
        if (item == null) return "";
        String type = typeName(item);
        String mat = materialName(item);
        if (!type.isEmpty() && !mat.isEmpty()) return type + ", " + mat;
        String display = stripQty(item.getDisplayName());
        if (display.contains(",")) return display;
        return type.isEmpty() ? display : type;
    }

    private static boolean ignoreMaterial(String type) {
        if (type == null) return false;
        String t = type.toLowerCase();
        if (t.equals("ore") || t.equals("ores")
                || t.equals("lump") || t.equals("lumps")) {
            return false;
        }
        if (t.equals("log") || t.equals("logs") || t.equals("wood")
                || t.startsWith("log ")) {
            return !selectiveWood;
        }
        if (t.equals("wood scrap") || t.equals("woodscraps") || t.equals("scrap")
                || t.startsWith("wood scrap")) {
            return !selectiveWoodScrap;
        }
        if (t.equals("sprout") || t.equals("sprouts") || t.startsWith("sprout ")) {
            return !selectiveSprout;
        }
        if (t.equals("meat") || t.equals("meats") || t.equals("fillet") || t.equals("fillets")) {
            return allMeat;
        }
        return true;
    }

    private static boolean sameCommodity(InventoryMetaItem a, InventoryMetaItem b) {
        if (a == null || b == null) return false;
        String ta = typeName(a);
        String tb = typeName(b);
        if (ta.isEmpty() || tb.isEmpty() || !ta.equalsIgnoreCase(tb)) return false;
        if (ignoreMaterial(ta)) return true;
        int ma = materialId(a);
        int mb = materialId(b);
        if (ma > 0 || mb > 0) return ma == mb;
        return coreName(a).equals(coreName(b));
    }

    private static void applyDefaultContainerTypes() {
        containerTypes.clear();
        int[] defaults = {
                469, 661, 662,
                311, 312, 851, 852,
                670,
                1119, 1120,
                1277, 1278, 1279,
                1311, 1312,
                1315, 1316, 1317
        };
        for (int i = 0; i < defaults.length; i++) {
            containerTypes.add(Integer.valueOf(defaults[i]));
        }
    }

    private static boolean isBulkContainerType(int type) {
        if (containerTypes.isEmpty()) applyDefaultContainerTypes();
        return containerTypes.contains(Integer.valueOf(type));
    }

    private static String itemModel(InventoryMetaItem item) {
        if (item == null) return "";
        String[] names = { "getModelName", "getModel", "getTypeName", "getIconName" };
        for (int i = 0; i < names.length; i++) {
            Object v = invokeNoArg(item, names[i]);
            if (v instanceof String && !((String) v).isEmpty()) return ((String) v).toLowerCase();
        }
        Object field = getFieldValue(item, "modelName");
        if (field instanceof String) return ((String) field).toLowerCase();
        return "";
    }

    private static boolean modelIsBulkContainer(String model) {
        if (model == null || model.isEmpty()) return false;
        return model.contains("storagebin")
                || model.contains("storage.bin")
                || model.contains("foodbin")
                || model.contains("food.bin")
                || model.contains("bulkcontainer")
                || model.contains("bulk.container")
                || model.contains("crate")
                || model.contains("larder")
                || model.contains("bsb");
    }

    private static boolean nameIsBulkContainer(String name) {
        if (name == null) return false;
        String n = name.toLowerCase();
        return n.contains("bulk storage")
                || n.contains("food storage")
                || n.contains("storage bin")
                || n.contains("crate")
                || n.contains("larder")
                || n.contains("bulk container");
    }

    private static boolean isBulkContainer(InventoryMetaItem item) {
        if (item == null) return false;
        try {
            if (isBulkContainerType(item.getType())) return true;
        } catch (Exception ignored) {}
        if (modelIsBulkContainer(itemModel(item))) return true;
        if (nameIsBulkContainer(coreName(item))) return true;
        try {
            if (nameIsBulkContainer(item.getDisplayName())) return true;
        } catch (Exception ignored) {}
        try {
            if (item.getChildren() != null) {
                for (InventoryMetaItem child : item.getChildren()) {
                    if (child != null && isLikelyBulkItem(child)) return true;
                }
            }
        } catch (Exception ignored) {}
        return false;
    }

    private static boolean isLikelyBulkItem(InventoryMetaItem item) {
        if (item == null) return false;
        try {
            if (item.getType() == 669) return true;
        } catch (Exception ignored) {}
        try {
            String display = item.getDisplayName();
            if (display != null && display.toLowerCase().matches(".*\\(\\d+x\\).*")) return true;
        } catch (Exception ignored) {}
        return false;
    }

    private static boolean isBulkCommodity(InventoryMetaItem item) {
        // Anything that lives in a BSB/FSB/crate is bulk. Type 669 is only
        // one possible client tag and is missing on this version.
        if (item == null) return false;
        if (isLikelyBulkItem(item)) return true;
        return findBulkAncestor(item) != null;
    }

    private static boolean looksLikeContainer(InventoryMetaItem item) {
        if (item == null) return false;
        if (isBulkContainer(item)) return true;
        String n = coreName(item);
        try {
            if (item.getType() == 20) return true;
        } catch (Exception ignored) {}
        if (n.contains("inventory") || n.contains("backpack")) return true;
        if (n.contains("wagon") || n.contains("cart")
                || n.contains("chest") || n.contains("crate") || n.contains("barrel")
                || n.contains("bin") || n.contains("larder") || n.contains("saddle")
                || n.contains("bulk")) return true;
        try {
            return item.getChildren() != null && !item.getChildren().isEmpty();
        } catch (Exception ignored) {}
        return false;
    }

    private static InventoryMetaItem getParent(InventoryMetaItem item) {
        if (item == null) return null;
        Object via = invokeNoArg(item, "getParent");
        if (via instanceof InventoryMetaItem) return (InventoryMetaItem) via;
        Object viaId = invokeNoArg(item, "getParentId");
        if (viaId instanceof Long) {
            InventoryMetaItem byId = findItemById((Long) viaId);
            if (byId != null) return byId;
        }
        return findParentByWalk(item);
    }

    private static InventoryMetaItem findParentByWalk(InventoryMetaItem child) {
        if (child == null) return null;
        long id = child.getId();
        for (InventoryMetaItem item : allKnownItems()) {
            if (item == null || item.getId() == id) continue;
            try {
                if (item.getChildren() == null) continue;
                for (InventoryMetaItem c : item.getChildren()) {
                    if (c != null && c.getId() == id) return item;
                }
            } catch (Exception ignored) {}
        }
        return null;
    }

    private static InventoryMetaItem findBulkAncestor(InventoryMetaItem item) {
        InventoryMetaItem cur = item;
        for (int i = 0; i < 8 && cur != null; i++) {
            InventoryMetaItem parent = getParent(cur);
            if (parent == null) break;
            if (isBulkContainer(parent)) return parent;
            cur = parent;
        }
        return null;
    }

    // ==================== INVENTORY WALK ====================
    private static InventoryMetaItem getRootFromList(InventoryListComponent ilc) {
        if (ilc == null) return null;
        Object listRoot = getFieldValue(ilc, "rootItem");
        if (listRoot instanceof InventoryMetaItem) return (InventoryMetaItem) listRoot;
        Object nested = getFieldValue(listRoot, "item");
        if (nested instanceof InventoryMetaItem) return (InventoryMetaItem) nested;
        // Resolving an ID here would call allKnownItems() again while that
        // very inventory snapshot is being built.
        return extractItem(listRoot, false);
    }

    private static InventoryListComponent findListComponent(Object obj) {
        if (obj == null) return null;
        if (obj instanceof InventoryListComponent) return (InventoryListComponent) obj;
        Object viaMethod = invokeNoArg(obj, "getInventoryListComponent");
        if (viaMethod instanceof InventoryListComponent) return (InventoryListComponent) viaMethod;
        Object viaField = getFieldValue(obj, "component");
        if (viaField instanceof InventoryListComponent) return (InventoryListComponent) viaField;
        return null;
    }

    private static void collectItems(InventoryMetaItem root, List<InventoryMetaItem> out) {
        if (root == null) return;
        java.util.IdentityHashMap<InventoryMetaItem, Boolean> seen = new java.util.IdentityHashMap<>();
        List<InventoryMetaItem> stack = new ArrayList<InventoryMetaItem>();
        stack.add(root);
        while (!stack.isEmpty()) {
            InventoryMetaItem item = stack.remove(stack.size() - 1);
            if (item == null || seen.put(item, Boolean.TRUE) != null) continue;
            out.add(item);
            if (item.getChildren() == null || item.getChildren().isEmpty()) continue;
            int start = stack.size();
            for (InventoryMetaItem child : item.getChildren()) stack.add(child);
            if (stack.size() > start + 1) java.util.Collections.reverse(stack.subList(start, stack.size()));
        }
    }

    private static List<InventoryMetaItem> allKnownItems() {
        List<InventoryMetaItem> out = new ArrayList<InventoryMetaItem>();
        if (hud == null || hud.getWorld() == null) return out;

        try {
            InventoryMetaItem root = hud.getWorld().getInventoryManager().getPlayerInventory().getRootItem();
            collectItems(root, out);
        } catch (Exception e) {
            debugLog("player inventory walk error: " + e.getMessage());
        }

        try {
            InventoryWindow invWin = hud.getInventoryWindow();
            if (invWin != null) {
                collectItems(getRootFromList(invWin.getInventoryListComponent()), out);
            }
        } catch (Exception ignored) {}

        try {
            Field compsField = HeadsUpDisplay.class.getDeclaredField("components");
            compsField.setAccessible(true);
            @SuppressWarnings("unchecked")
            List<WurmComponent> comps = (List<WurmComponent>) compsField.get(hud);
            if (comps != null) {
                for (WurmComponent c : comps) {
                    InventoryListComponent ilc = findListComponent(c);
                    if (ilc != null) collectItems(getRootFromList(ilc), out);
                }
            }
        } catch (Exception e) {
            debugLog("HUD component walk error: " + e.getMessage());
        }

        return out;
    }

    private static InventoryMetaItem findItemById(long id) {
        if (id <= 0) return null;
        for (InventoryMetaItem item : allKnownItems()) {
            try {
                if (item.getId() == id) return item;
            } catch (Exception ignored) {}
        }
        return null;
    }

    private static InventoryMetaItem extractItem(Object obj) {
        return extractItem(obj, true);
    }

    private static InventoryMetaItem extractItem(Object obj, boolean resolveId) {
        // UI wrappers can refer back to each other while a row is being moved.
        for (int depth = 0; obj != null && depth < 12; depth++) {
            if (obj instanceof InventoryMetaItem) return (InventoryMetaItem) obj;
            if (obj instanceof Long) return resolveId ? findItemById((Long) obj) : null;
            Object nested = getFieldValue(obj, "item");
            if (nested instanceof InventoryMetaItem) return (InventoryMetaItem) nested;
            Object viaGet = invokeNoArg(obj, "getItem");
            if (viaGet instanceof InventoryMetaItem) return (InventoryMetaItem) viaGet;
            if (nested == null || nested == obj) break;
            obj = nested;
        }
        if (resolveId && obj != null) {
            Object id = invokeNoArg(obj, "getId");
            if (id instanceof Number) return findItemById(((Number) id).longValue());
        }
        return null;
    }

    private static long[] getItemIds(List<InventoryMetaItem> items) {
        long[] ids = new long[items.size()];
        for (int i = 0; i < items.size(); i++) {
            ids[i] = items.get(i).getId();
        }
        return ids;
    }

    /**
     * Collapse inner weight units into their QL pile.
     * Do not walk into a type folder (handles / tenons) — that made matches=0.
     */
    private static InventoryMetaItem pileRow(InventoryMetaItem item) {
        InventoryMetaItem cur = item;
        for (int i = 0; i < 8 && cur != null; i++) {
            InventoryMetaItem parent = getParent(cur);
            if (parent == null || isBulkContainer(parent)) return cur;
            String ct = typeName(cur);
            String pt = typeName(parent);
            if (ct.isEmpty() || pt.isEmpty() || !ct.equalsIgnoreCase(pt)) return cur;
            int cm = materialId(cur);
            int pm = materialId(parent);
            if (cm > 0 && pm > 0 && cm != pm) return cur;
            if (pm == 0 && cm > 0) return cur;
            cur = parent;
        }
        return item;
    }

    /** @deprecated use pileRow — kept so older call sites compile if any remain */
    private static InventoryMetaItem commodityRow(InventoryMetaItem item) {
        return pileRow(item);
    }

    private static List<InventoryMetaItem> findAllQlGroups(InventoryMetaItem sample, Object dragNode, long[] sourceIds) {
        List<InventoryMetaItem> matches = new ArrayList<InventoryMetaItem>();
        if (sample == null) return matches;

        InventoryMetaItem row = pileRow(sample);
        InventoryMetaItem parent = findBulkAncestor(sample);
        if (parent == null) parent = getParent(row);

        List<InventoryMetaItem> pool = new ArrayList<InventoryMetaItem>();
        collectItems(parent, pool);
        if (dragNode != null) collectTreeItems(dragNode, pool, null);
        if (sourceIds != null) {
            for (int i = 0; i < sourceIds.length; i++) {
                InventoryMetaItem it = findItemById(sourceIds[i]);
                if (it != null) pool.add(it);
            }
        }
        if (parent != null) {
            for (InventoryMetaItem item : directContents(parent, parent.getId())) collectItems(item, pool);
        }

        java.util.LinkedHashMap<Long, InventoryMetaItem> unique =
                new java.util.LinkedHashMap<Long, InventoryMetaItem>();
        for (InventoryMetaItem item : pool) {
            if (item == null) continue;
            if (parent != null && item.getId() == parent.getId()) continue;
            if (isBulkContainer(item)) continue;
            if (!sameCommodity(sample, item) && !sameCommodity(row, item)) continue;
            InventoryMetaItem top = pileRow(item);
            if (top == null) top = item;
            if (parent != null && top.getId() == parent.getId()) continue;
            if (isBulkContainer(top)) continue;
            unique.put(Long.valueOf(top.getId()), top);
        }

        matches.addAll(unique.values());

        // SHIFT should behave like CTRL on the exact QL pile the player grabbed first,
        // then continue with the remaining QL groups of that commodity.
        // This makes the chosen quality deterministic instead of depending on scan order.
        if (row != null) {
            long grabbedRowId = row.getId();
            int grabbedIndex = -1;
            for (int i = 0; i < matches.size(); i++) {
                InventoryMetaItem candidate = matches.get(i);
                if (candidate != null && candidate.getId() == grabbedRowId) {
                    grabbedIndex = i;
                    break;
                }
            }
            if (grabbedIndex > 0) {
                InventoryMetaItem grabbed = matches.remove(grabbedIndex);
                matches.add(0, grabbed);
            } else if (grabbedIndex < 0) {
                matches.add(0, row);
            }
        }

        StringBuffer poolNames = new StringBuffer();
        int shown = 0;
        for (InventoryMetaItem item : pool) {
            if (item == null) continue;
            if (parent != null && item.getId() == parent.getId()) continue;
            if (shown > 0) poolNames.append(" | ");
            poolNames.append(coreName(item));
            if (++shown >= 12) { poolNames.append(" | …"); break; }
        }
        log("QL scan parent=" + (parent != null ? coreName(parent) + "#" + parent.getId() : "null")
                + " drag=" + (dragNode != null ? dragNode.getClass().getSimpleName() : "null")
                + " pool=" + pool.size() + " matches=" + matches.size()
                + " sample=" + coreName(row) + " mat=" + materialId(row)
                + " poolItems=[" + poolNames + "]");
        if (matches.isEmpty()) matches.add(row);
        return matches;
    }

    // Inspect the loaded windows once. Calling getParent for every known item
    // can recursively rebuild the entire inventory for every parent ID lookup.
    private static List<InventoryMetaItem> directContents(InventoryMetaItem parent, long parentId) {
        Map<Long, InventoryMetaItem> rows = new java.util.LinkedHashMap<Long, InventoryMetaItem>();
        List<InventoryMetaItem> known = allKnownItems();
        if (parent != null) known.add(0, parent);
        for (InventoryMetaItem item : known) {
            if (item == null) continue;
            if (item.getId() == parentId) {
                if (item.getChildren() != null) {
                    for (InventoryMetaItem child : item.getChildren()) {
                        if (child != null && child.getId() != parentId) rows.put(child.getId(), child);
                    }
                }
                continue;
            }
            if (rows.containsKey(item.getId())) continue;
            Object owner = invokeNoArg(item, "getParent");
            Object ownerId = owner instanceof InventoryMetaItem
                    ? Long.valueOf(((InventoryMetaItem) owner).getId()) : invokeNoArg(item, "getParentId");
            if (ownerId instanceof Long && ((Long) ownerId).longValue() == parentId) {
                rows.put(item.getId(), item);
            }
        }
        return new ArrayList<InventoryMetaItem>(rows.values());
    }

    /** Direct children of the dragged item's parent, excluding nested bags. */
    private static List<InventoryMetaItem> findAllInSameParent(InventoryMetaItem row, InventoryMetaItem parent) {
        List<InventoryMetaItem> matches = parent == null
                ? new ArrayList<InventoryMetaItem>() : directContents(parent, parent.getId());

        // CTRL+SHIFT should start with exactly what the player grabbed, then dump
        // the rest of the container. This mirrors CTRL first, then SHIFT, and
        // makes the result deterministic even if the inventory scan order changes.
        if (row != null) {
            long grabbedRowId = row.getId();
            int grabbedIndex = -1;
            for (int i = 0; i < matches.size(); i++) {
                InventoryMetaItem candidate = matches.get(i);
                if (candidate != null && candidate.getId() == grabbedRowId) {
                    grabbedIndex = i;
                    break;
                }
            }
            if (grabbedIndex > 0) {
                InventoryMetaItem grabbed = matches.remove(grabbedIndex);
                matches.add(0, grabbed);
            } else if (grabbedIndex < 0) {
                // Defensive fallback: if the scan somehow missed the dragged row,
                // still honor the user's explicit selection first.
                matches.add(0, row);
            }
        }

        log("dump scan parent=" + (parent != null ? coreName(parent) + "#" + parent.getId() : "null")
                + " items=" + matches.size()
                + " first=" + (matches.isEmpty() ? "none" : describeItem(matches.get(0))));
        if (matches.isEmpty() && row != null) matches.add(row);
        return matches;
    }

    // ==================== MOVE ====================
    private static void cancelVanillaDrag() {
        if (hud == null) return;
        try {
            invokeNoArg(hud, "resetDrag");
        } catch (Exception ignored) {}
    }

    private static int pileCount(InventoryMetaItem item) {
        if (item == null) return 0;
        try {
            if (item.getChildren() != null && !item.getChildren().isEmpty()) {
                return item.getChildren().size();
            }
        } catch (Exception ignored) {}
        return 0;
    }

    private static boolean deferCurrentForLater() {
        if (lastSentId == 0L) return false;
        Long key = Long.valueOf(lastSentId);
        Integer n = retryCount.get(key);
        int c = n == null ? 0 : n.intValue();
        if (c >= MAX_RETRIES || busyReplies >= MAX_RETRIES) {
            log("give up id=" + lastSentId + " after " + c + " deferrals");
            return false;
        }
        long backoff = 1000L << busyReplies++;
        nextMoveAllowedMs = Math.max(nextMoveAllowedMs, nowMs() + backoff);
        retryCount.put(key, Integer.valueOf(c + 1));
        moveQueue.add(key);
        log("defer id=" + lastSentId + " to end of queue (try " + (c + 1) + "/" + MAX_RETRIES
                + ") queue=" + moveQueueIndex + "/" + moveQueue.size());
        return true;
    }

    private static long nowMs() {
        return System.nanoTime() / 1000000L;
    }

    private static void enterPhase(MovePhase next, long delayMs) {
        if (next == MovePhase.WAITING_FOR_PROMPT) {
            selectedMax = false;
            nextSourceCheckMs = nowMs() + 500L;
            nextMoveAllowedMs = nowMs() + MIN_MOVE_INTERVAL_MS;
        }
        phase = next;
        deadlineMs = nowMs() + delayMs;
        log("phase=" + phase + " id=" + lastSentId + " " + moveQueueIndex + "/" + moveQueue.size());
    }

    private static Set<Long> retiredRows() {
        return retiredBySource.computeIfAbsent(current.sourceId, key -> new HashSet<Long>());
    }

    // Always resolve against the live source. Finding an ID somewhere in an
    // open inventory is insufficient, since it may already be at the target.
    private static Map<Long, InventoryMetaItem> liveRows() {
        List<InventoryMetaItem> pool = directContents(null, current.sourceId);
        Map<Long, InventoryMetaItem> rows = new java.util.LinkedHashMap<Long, InventoryMetaItem>();
        Set<Long> retired = retiredRows();
        for (int index = 0; index < pool.size(); index++) {
            InventoryMetaItem item = pool.get(index);
            if (item == null) continue;
            long id = item.getId();
            if (id == current.sourceId || id == current.destId || retired.contains(id)) continue;
            if (rows.containsKey(id)) continue;
            rows.put(id, item);
            // Follow QL grouping rows, never the destination or another bin.
            if (current.shift && !current.whole && item.getChildren() != null
                    && !item.getChildren().isEmpty() && !isBulkContainer(item) && item.getType() != 20) {
                for (InventoryMetaItem child : item.getChildren()) pool.add(child);
            }
        }
        return rows;
    }

    private static boolean currentRowPresent() {
        if (current == null || lastSentId == 0L) return false;
        InventoryMetaItem item = liveRows().get(lastSentId);
        if (item == null) return false;
        if (pendingSource == null) pendingSource = item;
        return true;
    }

    private static void discardPendingWindow() {
        Object window = pendingAmountWindow;
        pendingAmountWindow = null;
        if (window != null && hud != null) {
            invokeMethod(hud, "removeComponent", new Class<?>[] { WurmComponent.class }, new Object[] { window });
        }
    }

    private static void skipMissingRow() {
        if (current != null) {
            log("skip missing id=" + lastSentId + " in source=" + current.sourceId);
            retiredRows().add(lastSentId);
        }
        discardPendingWindow();
        if (current == null && requests.isEmpty()) resetTransfer();
        else enterPhase(MovePhase.NEXT, STEP_GAP_MS);
    }

    private static void onTransferTick() {
        if (!transferActive()) return;
        abortIfEscape();
        if (!transferActive()) return;
        if (hud == null || hud.getWorld() == null) {
            resetTransfer();
            return;
        }
        refreshBusyMessage();
        if (pendingAmountWindow != null) {
            Object window = pendingAmountWindow;
            Object components = getFieldValue(hud, "components");
            boolean closed = components instanceof List && !((List<?>) components).contains(window);
            if (phase == MovePhase.MANUAL) {
                if (!closed) {
                    if (nowMs() >= nextSourceCheckMs) {
                        nextSourceCheckMs = nowMs() + 1000L;
                        if (!currentRowPresent()) skipMissingRow();
                    }
                    return;
                }
                // A plain drag leaves the amount to the player. Allow its
                // result to arrive, or continue if the dialog was dismissed.
                pendingAmountWindow = null;
                enterPhase(MovePhase.SELECTED, SELECTION_GRACE_MS);
                return;
            }
            pendingAmountWindow = null;
            if (phase != MovePhase.IDLE && phase != MovePhase.WAITING_FOR_PROMPT) return;
            if (closed) {
                if (current == null || !currentRowPresent()) skipMissingRow();
                else abortQueue("amount window already closed");
                return;
            }
            submitAmountWindow(window);
            return;
        }

        long now = nowMs();
        if (phase == MovePhase.WAITING_FOR_PROMPT && now >= nextSourceCheckMs && now < deadlineMs) {
            // A vanished row or a normal item move may never produce a BML.
            nextSourceCheckMs = now + 1000L;
            if (!currentRowPresent()) skipMissingRow();
            return;
        }
        if (now < deadlineMs) return;
        if (phase == MovePhase.NEXT || phase == MovePhase.SELECTED) {
            if (now < nextMoveAllowedMs) return;
            if (phase == MovePhase.SELECTED) {
                busyReplies = 0;
                if (selectedMax) retiredRows().add(lastSentId);
            }
            sendNextQueuedMove();
        } else if (current != null && !currentRowPresent()) {
            skipMissingRow();
        } else {
            // With a live row and no reply, a server question may still be open.
            abortQueue("timed out in " + phase + " for id=" + lastSentId);
        }
    }

    private static void sendNextQueuedMove() {
        // Skip an empty request or a run of absent IDs without recursion,
        // waiting for another server timeout, or sending an empty move.
        while (true) {
            if (current == null || (moveQueueIndex >= moveQueue.size() && !maybeRescanSource())) {
                if (requests.isEmpty()) {
                    resetTransfer();
                    announceOnscreen("Transfer Complete!");
                    return;
                }
                beginRequest(requests.removeFirst(), false);
            }
            Set<Long> retired = retiredRows();
            Map<Long, InventoryMetaItem> rows = null;
            while (moveQueueIndex < moveQueue.size()) {
                lastSentId = moveQueue.get(moveQueueIndex++).longValue();
                if (retired.contains(lastSentId)) continue;
                if (rows == null) rows = liveRows();
                InventoryMetaItem item = rows.get(lastSentId);
                if (item == null) {
                    retired.add(lastSentId);
                    log("skip missing id=" + lastSentId + " in source=" + current.sourceId);
                    continue;
                }
                if (pendingSource == null) pendingSource = item;
                enterPhase(MovePhase.WAITING_FOR_PROMPT, REPLY_TIMEOUT_MS);
                sendCurrentMove();
                return;
            }
        }
    }

    private static void sendCurrentMove() {
        try {
            isMoving = true;
            hud.getWorld().getServerConnection().sendMoveSomeItems(current.destId, new long[] { lastSentId });
        } finally {
            isMoving = false;
        }
    }

    private static String describeItem(InventoryMetaItem item) {
        if (item == null) return "null";
        short type = -1;
        try { type = item.getType(); } catch (Exception ignored) {}
        String model = itemModel(item);
        String base = "";
        try { base = stripQty(item.getBaseName()); } catch (Exception ignored) {}
        return coreName(item) + "#" + item.getId() + " type=" + type
                + " base=" + base
                + " mat=" + materialId(item)
                + (model.isEmpty() ? "" : " model=" + model);
    }

    private static boolean nodeIsSelected(Object node) {
        Object v = getFieldValue(node, "isSelected");
        return v instanceof Boolean && (Boolean) v;
    }

    /**
     * Prefer the specific row (lump, gold) over the group header (lump).
     */
    private static InventoryMetaItem pickSourceFromDrag(Object drag) {
        if (drag == null) return null;

        List<InventoryMetaItem> selected = new ArrayList<InventoryMetaItem>();
        List<InventoryMetaItem> withMaterial = new ArrayList<InventoryMetaItem>();
        List<InventoryMetaItem> all = new ArrayList<InventoryMetaItem>();
        collectTreeItems(drag, all, selected);

        for (InventoryMetaItem it : all) {
            if (it == null) continue;
            if (coreName(it).contains(",")) withMaterial.add(it);
        }

        if (selected.size() == 1) return selected.get(0);
        if (selected.size() > 1) {
            for (InventoryMetaItem it : selected) {
                if (coreName(it).contains(",")) return it;
            }
            return selected.get(0);
        }

        InventoryMetaItem direct = extractItem(drag);
        if (direct != null && coreName(direct).contains(",")) return direct;

        if (withMaterial.size() == 1) return withMaterial.get(0);
        if (direct != null) return direct;
        if (!withMaterial.isEmpty()) return withMaterial.get(0);
        if (!all.isEmpty()) return all.get(0);
        return direct;
    }

    private static void collectTreeItems(Object root, List<InventoryMetaItem> out,
                                         List<InventoryMetaItem> selected) {
        java.util.IdentityHashMap<Object, Boolean> seen = new java.util.IdentityHashMap<>();
        List<Object> stack = new ArrayList<Object>();
        stack.add(root);
        while (!stack.isEmpty()) {
            Object node = stack.remove(stack.size() - 1);
            if (node == null || seen.put(node, Boolean.TRUE) != null) continue;
            InventoryMetaItem item = extractItem(node);
            if (item != null) {
                out.add(item);
                if (selected != null && nodeIsSelected(node)) selected.add(item);
            }
            Object children = getFieldValue(node, "children");
            int start = stack.size();
            if (children instanceof List) stack.addAll((List<?>) children);
            else if (children instanceof Object[]) java.util.Collections.addAll(stack, (Object[]) children);
            if (stack.size() > start + 1) java.util.Collections.reverse(stack.subList(start, stack.size()));
        }
    }

    private static long worldHoverId() {
        try {
            if (hud == null || hud.getWorld() == null) return -1L;
            Object hover = hud.getWorld().getCurrentHoveredObject();
            if (hover == null) return -1L;
            Object id = invokeNoArg(hover, "getId");
            if (id instanceof Long) return (Long) id;
            if (id instanceof Integer) return ((Integer) id).longValue();
        } catch (Exception ignored) {}
        return -1L;
    }

    private static String worldHoverName() {
        try {
            if (hud == null || hud.getWorld() == null) return "";
            Object hover = hud.getWorld().getCurrentHoveredObject();
            if (hover == null) return "";
            Object n = invokeNoArg(hover, "getHoverName");
            if (n instanceof String) return (String) n;
            n = invokeNoArg(hover, "getName");
            if (n instanceof String) return (String) n;
        } catch (Exception ignored) {}
        return "";
    }

    private static boolean transferActive() {
        return phase != MovePhase.IDLE || pendingAmountWindow != null;
    }

    private static TransferRequest captureRequest(long destId, InventoryMetaItem source,
                                                   boolean shift, boolean ctrl, Object node, long[] sourceIds) {
        if (source == null || destId <= 0) return null;
        boolean manual = !shift && !ctrl;
        boolean dumpAll = shift && ctrl;
        InventoryMetaItem row = manual ? source : commodityRow(source);
        InventoryMetaItem srcParent = getParent(row);
        if (srcParent == null || srcParent.getId() == destId || row.getId() == destId) return null;

        if (manual) {
            long[] ids = sourceIds.length == 0 ? new long[] { row.getId() } : sourceIds.clone();
            return new TransferRequest(srcParent.getId(), destId, ids, true, false, false);
        }

        List<InventoryMetaItem> all = new ArrayList<InventoryMetaItem>();
        if (dumpAll) {
            // Keep the single-commodity shortcut, including its QL grouping.
            List<InventoryMetaItem> containerItems = findAllInSameParent(row, srcParent);
            boolean onlyThisCommodity = !containerItems.isEmpty();
            for (int i = 0; i < containerItems.size(); i++) {
                InventoryMetaItem candidate = containerItems.get(i);
                if (candidate == null) continue;
                if (!sameCommodity(source, candidate)
                        && (row == null || !sameCommodity(row, candidate))) {
                    onlyThisCommodity = false;
                    break;
                }
            }
            if (onlyThisCommodity) {
                log("CTRL+SHIFT single commodity detected – using SHIFT category transfer");
                dumpAll = false;
                all.addAll(findAllQlGroups(source, node, sourceIds));
            } else {
                all.addAll(containerItems);
            }
        } else if (shift) {
            all.addAll(findAllQlGroups(source, node, sourceIds));
        } else {
            all.add(row != null ? row : source);
        }
        if (shift && !dumpAll) {
            InventoryMetaItem bulk = findBulkAncestor(source);
            if (bulk != null) srcParent = bulk;
        }
        if (srcParent.getId() == destId || all.isEmpty()) return null;
        return new TransferRequest(srcParent.getId(), destId, getItemIds(all), false, shift, dumpAll);
    }

    private static void beginRequest(TransferRequest request, boolean firstAlreadySent) {
        current = request;
        // Only an immediate Shift transfer may discover new rows on rescan.
        // A deferred request is limited to what the player selected earlier.
        rescanEnabled = firstAlreadySent && request.shift;
        pendingSource = null;
        rescanPass = 0;
        moveQueue.clear();
        retryCount.clear();
        for (long id : request.ids) moveQueue.add(id);
        // Vanilla already sent the first row (or the entire plain selection).
        moveQueueIndex = firstAlreadySent ? (request.manual ? request.ids.length : 1) : 0;
        lastSentId = firstAlreadySent ? request.ids[0] : 0L;
        if (firstAlreadySent) {
            enterPhase(MovePhase.WAITING_FOR_PROMPT, REPLY_TIMEOUT_MS);
        }
        log("transfer from=" + request.sourceId + " to=" + request.destId
                + " rows=" + request.ids.length + " manual=" + request.manual);
        if (!busyMessageWanted) showBusyMessage();
    }

    private static void startFromAmountMenu() {
        // Fallback for drop paths where only the amount window was observed.
        TransferRequest request = captureRequest(lastShiftDestId, lastShiftSource,
                dragShift, dragCtrl, lastDragNode, lastDropSourceIds);
        if (request != null) beginRequest(request, true);
    }

    private static void queuePlayerDrop(Object[] args) {
        PlayerDrop drop = playerDrop;
        if (drop == null || drop.captured || args == null || args.length < 2
                || !(args[0] instanceof Long) || !(args[1] instanceof long[])) return;
        long destId = (Long) args[0];
        long[] ids = (long[]) args[1];
        if (destId <= 0 || ids.length == 0) return;
        InventoryMetaItem source = findItemById(ids[0]);
        if (source == null) source = pickSourceFromDrag(drop.node);
        for (int i = 1; source == null && i < ids.length; i++) source = findItemById(ids[i]);
        boolean bulk = isBulkCommodity(source);
        TransferRequest request = captureRequest(destId, source, bulk && drop.shift, bulk && drop.ctrl, drop.node, ids);
        if (request == null) return;
        drop.captured = true;
        requests.addLast(request);
        announceOnscreen("transfer queued");
    }

    private static InventoryListComponent findListForItem(InventoryMetaItem item) {
        if (hud == null || item == null) return null;
        try {
            InventoryWindow invWin = hud.getInventoryWindow();
            if (invWin != null) {
                InventoryListComponent ilc = invWin.getInventoryListComponent();
                if (listContains(ilc, item.getId())) return ilc;
            }
        } catch (Exception ignored) {}
        try {
            Field compsField = HeadsUpDisplay.class.getDeclaredField("components");
            compsField.setAccessible(true);
            @SuppressWarnings("unchecked")
            List<WurmComponent> comps = (List<WurmComponent>) compsField.get(hud);
            if (comps != null) {
                for (WurmComponent c : comps) {
                    InventoryListComponent ilc = findListComponent(c);
                    if (listContains(ilc, item.getId())) return ilc;
                }
            }
        } catch (Exception ignored) {}
        return null;
    }

    private static boolean listContains(InventoryListComponent ilc, long id) {
        InventoryMetaItem root = getRootFromList(ilc);
        if (root == null) return false;
        if (root.getId() == id) return true;
        try {
            if (root.getChildren() != null) {
                for (InventoryMetaItem c : root.getChildren()) {
                    if (c != null && c.getId() == id) return true;
                }
            }
        } catch (Exception ignored) {}
        return false;
    }

    /**
     * Item under the cursor in a list (the wagon row you dropped onto, the BSB
     * line, or a commodity already in the destination bin).
     */
    private static InventoryMetaItem itemAtPoint(InventoryListComponent list, int x, int y) {
        if (list == null) return null;
        Object node = invokeMethod(list, "getDraggableComponentAt",
                new Class<?>[] { int.class, int.class },
                new Object[] { x, y });
        return extractItem(node);
    }

    /**
     * Destination container for a drop. The open window may be a wagon that
     * only *holds* the BSB — we want the BSB under the cursor, not the wagon
     * and not the player inventory the server uses as a transit path.
     */
    private static InventoryMetaItem resolveDestContainer(InventoryListComponent list, int x, int y) {
        InventoryMetaItem hovered = itemAtPoint(list, x, y);
        if (hovered != null) {
            if (isBulkContainer(hovered)) return hovered;
            InventoryMetaItem ancestor = findBulkAncestor(hovered);
            if (ancestor != null) return ancestor;
            InventoryMetaItem parent = getParent(hovered);
            if (parent != null && isBulkContainer(parent)) return parent;
        }

        long id = invokeDroppedOnTargetId(list, x, y);
        InventoryMetaItem byId = findItemById(id);
        if (byId != null) {
            if (isBulkContainer(byId)) return byId;
            InventoryMetaItem parent = getParent(byId);
            if (parent != null && isBulkContainer(parent)) return parent;
        }

        InventoryMetaItem root = getRootFromList(list);
        if (root != null && isBulkContainer(root)) return root;
        return null;
    }

    private static long destIdFromList(InventoryListComponent list, int x, int y) {
        InventoryMetaItem dest = resolveDestContainer(list, x, y);
        if (dest != null) return dest.getId();
        if (list == null) return -1L;
        long id = invokeDroppedOnTargetId(list, x, y);
        if (id > 0) return id;
        InventoryMetaItem root = getRootFromList(list);
        return root != null ? root.getId() : -1L;
    }

    private static void onItemDropped(Object proxy, Object[] args) {
        if (isMoving || transferActive() || args == null || args.length < 3) return;

        // This is the authoritative player-drag observation point.  A plain drag
        // gets one manual question; any modified drag clears that exception.
        recordPlayerDragQuestionPolicy();

        // For a plain drag we only arm the exception and then leave the transfer
        // itself completely vanilla.
        if (!dragShift && !dragCtrl) return;

        int x = args[0] instanceof Integer ? (Integer) args[0] : 0;
        int y = args[1] instanceof Integer ? (Integer) args[1] : 0;
        lastDragNode = args[2];
        InventoryMetaItem source = pickSourceFromDrag(args[2]);
        InventoryListComponent destList = findListComponent(proxy);
        InventoryMetaItem hovered = itemAtPoint(destList, x, y);
        InventoryMetaItem destContainer = resolveDestContainer(destList, x, y);
        long destId = destContainer != null ? destContainer.getId() : destIdFromList(destList, x, y);

        log("itemDropped source=" + (source != null ? coreName(source) + "#" + source.getId() : "null")
                + " hovered=" + (hovered != null ? coreName(hovered) : "null")
                + " dest=" + (destContainer != null ? coreName(destContainer) + "#" + destContainer.getId() : ("id=" + destId))
                + " drag=" + (args[2] != null ? args[2].getClass().getSimpleName() : "null"));

        rememberShiftDrop(destId, source);
    }

    private static void rememberShiftDrop(long destId, InventoryMetaItem source) {
        if (transferActive() || (source == null && destId <= 0)) return;
        if (destId > 0) lastShiftDestId = destId;
        if (source != null) lastShiftSource = source;
        log("remember drop dest=" + destId
                + " source=" + describeItem(source)
                + " – wait for Removing items menu");
    }

    /**
     * handleDrop(long destId, long[] sourceIds) – vanilla path after the amount box.
     * Do not start our queue here. Wait for the amount menu.
     */
    private static boolean onHandleDrop(Object[] args) {
        if (isMoving) return false;
        if (transferActive()) {
            queuePlayerDrop(args);
            return true;
        }
        if (args != null && args.length >= 2 && args[1] instanceof long[]) {
            lastDropSourceIds = (long[]) args[1];
            log("handleDrop destId=" + args[0] + " sources=" + lastDropSourceIds.length);
        }
        if (args == null || args.length < 2) return false;
        if (!(args[0] instanceof Long) || !(args[1] instanceof long[])) return false;

        long destId = (Long) args[0];
        long[] sourceIds = (long[]) args[1];
        if (sourceIds.length == 0) return false;

        InventoryMetaItem source = null;
        for (int i = 0; i < sourceIds.length; i++) {
            InventoryMetaItem it = findItemById(sourceIds[i]);
            if (it != null) { source = it; break; }
        }
        rememberShiftDrop(destId, source);
        return false;
    }

    private static boolean onItemDroppedAmount(Object[] args) {
        if (isMoving || args == null || args.length < 2) return false;
        InventoryMetaItem source = extractItem(args[0]);
        long destId = -1L;
        if (args[1] instanceof Long) destId = (Long) args[1];
        rememberShiftDrop(destId, source);
        return false;
    }

    private static long parseHeaveHoMs(String t) {
        int amount = -1;
        int rate = -1;
        int paren = t.indexOf('(');
        if (paren >= 0) {
            int end = t.indexOf(')', paren);
            if (end > paren) {
                try {
                    amount = Integer.parseInt(t.substring(paren + 1, end).trim());
                } catch (Exception ignored) {}
            }
        }
        int rateAt = t.indexOf("rate of ");
        if (rateAt >= 0) {
            int from = rateAt + 8;
            int to = from;
            while (to < t.length() && t.charAt(to) >= '0' && t.charAt(to) <= '9') to++;
            if (to > from) {
                try {
                    rate = Integer.parseInt(t.substring(from, to));
                } catch (Exception ignored) {}
            }
        }
        if (amount > 0 && rate > 0) {
            return ((amount + (long) rate - 1) / rate) * 1000L + 1500L;
        }
        if (amount > 0) {
            return amount * 200L + 5000L;
        }
        return 15000L;
    }

    private static boolean maybeRescanSource() {
        if (!rescanEnabled || pendingSource == null || rescanPass >= MAX_RESCAN_PASSES) return false;
        Map<Long, InventoryMetaItem> rows = liveRows();
        Map<Long, InventoryMetaItem> unique = new java.util.LinkedHashMap<Long, InventoryMetaItem>();
        for (InventoryMetaItem item : rows.values()) {
            if (isBulkContainer(item)) continue;
            if (!current.whole && !sameCommodity(pendingSource, item)) continue;
            InventoryMetaItem top = current.whole ? item : pileRow(item);
            if (top == null || !rows.containsKey(top.getId()) || isBulkContainer(top)) continue;
            unique.put(top.getId(), top);
        }
        List<InventoryMetaItem> left = new ArrayList<InventoryMetaItem>();
        left.addAll(unique.values());
        if (left.isEmpty()) {
            log("rescan: source empty of \""
                    + (ignoreMaterial(typeName(pendingSource)) ? typeName(pendingSource) : coreName(pendingSource))
                    + "\"");
            return false;
        }
        rescanPass++;
        moveQueue.clear();
        for (int i = 0; i < left.size(); i++) moveQueue.add(Long.valueOf(left.get(i).getId()));
        moveQueueIndex = 0;
        lastSentId = 0L;
        log("rescan pass " + rescanPass + " – " + left.size() + " still in source, running again");
        return true;
    }

    private static void showBusyMessage() {
        busyMessageWanted = true;
        if (hud == null) return;
        if (busyOnScreenMessage != null) {
            refreshBusyMessage();
            return;
        }
        try {
            hud.addOnscreenMessage("Transferring items...", 1f, 1f, 1f, (byte) 1);
            Object viewer = hud.getOnscreenMessageViewer();
            Object listObj = getFieldValue(viewer, "messageList");
            if (listObj instanceof List) {
                List<?> list = (List<?>) listObj;
                for (int i = list.size() - 1; i >= 0; i--) {
                    Object msg = list.get(i);
                    Object text = invokeNoArg(msg, "getMessage");
                    if ("Transferring items...".equals(text)) {
                        busyOnScreenMessage = msg;
                        break;
                    }
                }
            }
            refreshBusyMessage();
        } catch (Throwable t) {
            log("busy message create failed: " + t.getMessage());
        }
    }

    private static void refreshBusyMessage() {
        if (!busyMessageWanted || busyOnScreenMessage == null) return;
        try {
            setFieldValue(busyOnScreenMessage, "time", Float.valueOf(0f));
            setFieldValue(busyOnScreenMessage, "fadeMultiplier", Float.valueOf(1f));
            setFieldValue(busyOnScreenMessage, "showMessage", Boolean.TRUE);
        } catch (Throwable ignored) {}
    }

    private static void hideBusyMessage() {
        busyMessageWanted = false;
        if (busyOnScreenMessage != null) {
            try { setFieldValue(busyOnScreenMessage, "showMessage", Boolean.FALSE); } catch (Throwable ignored) {}
        }
        busyOnScreenMessage = null;
    }

    private static void setFieldValue(Object obj, String name, Object value) {
        if (obj == null) return;
        Class<?> cls = obj.getClass();
        while (cls != null && cls != Object.class) {
            try {
                Field f = cls.getDeclaredField(name);
                f.setAccessible(true);
                f.set(obj, value);
                return;
            } catch (Exception ignored) {}
            cls = cls.getSuperclass();
        }
    }

    private static void announceOnscreen(String msg) {
        if (msg == null || msg.isEmpty()) return;
        log(msg);
        if (hud == null) return;
        try {
            hud.getClass()
                    .getMethod("addOnscreenMessage", String.class, float.class, float.class, float.class, byte.class)
                    .invoke(hud, msg, Float.valueOf(1f), Float.valueOf(1f), Float.valueOf(1f), Byte.valueOf((byte) 1));
        } catch (Exception e) {
            try {
                hud.consoleOutput(">>> " + msg);
            } catch (Exception ignored) {}
        }
    }

    private static boolean isGameCap(String reason) {
        if (reason == null) return false;
        String r = reason.toLowerCase();
        return r.contains("fit")
                || r.contains("space")
                || r.contains("carry")
                || r.contains("strong enough")
                || r.contains("only ore")
                || r.contains("will not accept")
                || r.contains("can not be put")
                || r.contains("cannot be put")
                || r.contains("can't be put")
                || r.contains("any more items");
    }

    private static void resetTransfer() {
        requests.clear();
        retiredBySource.clear();
        current = null;
        rescanEnabled = false;
        phase = MovePhase.IDLE;
        deadlineMs = 0L;
        pendingAmountWindow = null;
        autoNextTransferQuestion = false;
        leaveNextTransferQuestionManual = false;
        lastShiftSource = null;
        lastShiftDestId = -1L;
        lastDragNode = null;
        lastDropSourceIds = new long[0];
        pendingSource = null;
        moveQueue.clear();
        retryCount.clear();
        moveQueueIndex = 0;
        lastSentId = 0L;
        busyReplies = 0;
        selectedMax = false;
        hideBusyMessage();
    }

    private static void abortQueue(String reason) {
        log("queue abort: " + reason);
        boolean capped = isGameCap(reason);
        // Consecutive identical retries cannot make room in a full target.
        // Leave later requests intact since a different move can free space.
        while (capped && current != null && !current.manual && !requests.isEmpty()) {
            TransferRequest queued = requests.peekFirst();
            if (queued.manual || queued.sourceId != current.sourceId || queued.destId != current.destId
                    || !java.util.Arrays.equals(queued.ids, current.ids)) break;
            requests.removeFirst();
        }
        if (capped && !requests.isEmpty()) {
            // A full destination only terminates the request targeting it.
            current = null;
            discardPendingWindow();
            enterPhase(MovePhase.NEXT, RESCAN_GAP_MS);
        } else {
            resetTransfer();
        }
        announceOnscreen(capped ? "Transfer Capped!" : "Transfer Stopped!");
    }

    private static void onEventText(String text) {
        if (phase == MovePhase.IDLE || current == null || text == null || text.isEmpty()) return;
        String t = text.trim().toLowerCase();
        if (t.contains("[") && t.contains("]")) {
            int close = t.indexOf(']');
            if (close > 0 && close + 1 < t.length()) t = t.substring(close + 1).trim();
        }

        log("event: " + text);

        if (t.contains("can not even carry") || t.contains("cannot even carry")
                || t.contains("can't carry") || t.contains("you are not strong enough")
                || t.contains("not enough space") || t.contains("will not fit")
                || t.contains("can not even fit") || t.contains("cannot even fit")
                || t.contains("can't fit") || t.contains("any more items")
                || t.contains("only ore can be put")
                || t.contains("can not be put") || t.contains("cannot be put")
                || t.contains("can't be put") || t.contains("will not accept")) {
            abortQueue(text);
            return;
        }

        if (phase != MovePhase.NEXT && (t.contains("no such item")
                || t.contains("item is no longer") || t.contains("item no longer exists")
                || t.contains("item could not be found") || t.contains("item was not found")
                || t.contains("item not found") || t.contains("cannot find that item")
                || t.contains("can not find that item") || t.contains("can't find that item")
                || t.contains("there is nothing to remove") || t.contains("does not contain any of those")
                || t.contains("no longer in the container") || t.contains("container is empty")
                || t.contains("you cannot find the item") || t.contains("you can not find the item")
                || t.contains("you can't find the item") || t.contains("there are no more of those"))) {
            skipMissingRow();
            return;
        }

        if (t.contains("you get a ") && phase == MovePhase.WAITING_FOR_RESULT
                && !currentRowPresent()) {
            skipMissingRow();
            return;
        }

        if (t.contains("you stop") || t.contains("you interrupt")) {
            abortQueue(text);
            return;
        }

        if (phase == MovePhase.NEXT) return;
        if (t.contains("you answered an old question")) {
            if (!currentRowPresent()) skipMissingRow();
            else abortQueue(text);
            return;
        }
        if (t.contains("already busy")) {
            discardPendingWindow();
            if (deferCurrentForLater()) enterPhase(MovePhase.NEXT, STEP_GAP_MS);
            else abortQueue("too many busy replies");
            return;
        }
        if (phase == MovePhase.WAITING_FOR_PROMPT) return;
        if (phase == MovePhase.MANUAL) {
            if (!t.contains("you selected ") && !t.contains("queueing bulk item move")) return;
            pendingAmountWindow = null;
            enterPhase(MovePhase.SELECTED, SELECTION_GRACE_MS);
        }

        // Selecting max acknowledges the amount. A bulk move can still be
        // refused afterwards. Some other destinations only send the selection.
        if (t.contains("you selected max")) {
            selectedMax = true;
            if (phase == MovePhase.WAITING_FOR_RESULT) enterPhase(MovePhase.SELECTED, SELECTION_GRACE_MS);
        } else if (t.contains("queueing bulk item move") || t.contains("from one bulk container to another")) {
            enterPhase(MovePhase.MOVING, REPLY_TIMEOUT_MS);
        } else if (t.contains("heave-ho") || t.contains("moving a whole")) {
            enterPhase(MovePhase.MOVING, Math.max(REPLY_TIMEOUT_MS, parseHeaveHoMs(t)));
        } else if ("done!".equals(t) && (phase == MovePhase.MOVING || phase == MovePhase.SELECTED)) {
            busyReplies = 0;
            if (!current.manual || selectedMax) retiredRows().add(lastSentId);
            // Let the inventory settle before a rescan or the next request.
            boolean atEnd = moveQueueIndex == moveQueue.size();
            enterPhase(MovePhase.NEXT, atEnd && (current.shift || !requests.isEmpty()) ? RESCAN_GAP_MS : STEP_GAP_MS);
        }
    }

    // Observe only the fully added window. Closing it from a constructor or
    // setTitle can re-enter the HUD while the same window is being created.
    private static void onAmountWindowAdded(Object wc) {
        if (!tickSeen || wc == null || pendingAmountWindow != null) return;
        if (!wc.getClass().getSimpleName().toLowerCase().contains("bmlwindow")) return;
        Object title = getFieldValue(wc, "title");
        if (!(title instanceof String) || !looksLikeAmountPrompt((String) title)) return;

        if (phase == MovePhase.IDLE) {
            boolean owned = autoNextTransferQuestion && !leaveNextTransferQuestionManual;
            autoNextTransferQuestion = false;
            leaveNextTransferQuestionManual = false;
            if (!owned) return;
        } else if (phase != MovePhase.WAITING_FOR_PROMPT) {
            return;
        }
        if (current != null && current.manual) enterPhase(MovePhase.MANUAL, 0L);
        pendingAmountWindow = wc;
    }

    private static void submitAmountWindow(Object wc) {
        try {
            Method click = null;
            Class<?> c = wc.getClass();
            while (c != null && click == null) {
                Method[] ms = c.getDeclaredMethods();
                for (int i = 0; i < ms.length; i++) {
                    if (ms[i].getName().equals("processButtonPressed")
                            && ms[i].getParameterTypes().length == 1
                            && ms[i].getParameterTypes()[0] == String.class) {
                        click = ms[i];
                        break;
                    }
                }
                c = c.getSuperclass();
            }
            if (click == null) {
                abortQueue("BML processButtonPressed(String) not found");
                return;
            }
            click.setAccessible(true);
            if (phase == MovePhase.IDLE) startFromAmountMenu();
            if (!currentRowPresent()) {
                // Discard the obsolete window without answering it.
                pendingAmountWindow = wc;
                skipMissingRow();
                return;
            }
            enterPhase(MovePhase.WAITING_FOR_RESULT, REPLY_TIMEOUT_MS);
            // Release ownership before invoking the listener. It closes the
            // window itself, and may synchronously deliver another event.
            click.invoke(wc, "submit");
            nextMoveAllowedMs = Math.max(nextMoveAllowedMs, nowMs() + MIN_MOVE_INTERVAL_MS);
            log("BML submitted for id=" + lastSentId);
        } catch (Exception e) {
            abortQueue("BML submit error: " + e);
        }
    }

    private static boolean looksLikeAmountPrompt(String text) {
        if (text == null) return false;
        String t = text.toLowerCase();
        return t.contains("how many")
                || t.contains("removing items")
                || t.contains("wish to remove")
                || t.contains("wish to transfer")
                || t.contains("all items");
    }

    private static boolean interceptSendMove(Object[] args) {
        if (isMoving) return false;
        if (transferActive()) {
            queuePlayerDrop(args);
            return true;
        }
        if (args == null || args.length < 2) return false;
        if (!(args[0] instanceof Long) || !(args[1] instanceof long[])) return false;
        long destId = (Long) args[0];
        long[] ids = (long[]) args[1];
        if (destId <= 0 || ids == null || ids.length == 0) return false;
        lastDropSourceIds = ids;
        InventoryMetaItem source = findItemById(ids[0]);
        if (source == null) source = lastShiftSource;
        log("vanilla sendMoveSomeItems dest=" + destId + " n=" + ids.length
                + " first=" + describeItem(source) + " – wait for menu");
        rememberShiftDrop(destId, source);
        // Reserve the very first question before returning to vanilla. A
        // second drag can arrive before the server opens the amount window.
        if (tickSeen && playerDrop != null && isBulkCommodity(source)) {
            TransferRequest request = captureRequest(destId, source, dragShift, dragCtrl, lastDragNode, ids);
            if (request != null) {
                playerDrop.captured = true;
                autoNextTransferQuestion = false;
                leaveNextTransferQuestionManual = false;
                beginRequest(request, true);
                if (!currentRowPresent()) {
                    skipMissingRow();
                    return true;
                }
            }
        }
        return false;
    }

    private static boolean isStopAction(PlayerAction act) {
        if (act == null) return false;
        short id = act.getId();
        if (id == 0) return true;
        String s = String.valueOf(act).toLowerCase();
        return s.contains("stop") || s.contains("main_menu") || s.contains("main menu");
    }

    private static void rememberPlayerAction(PlayerAction act, long a1, long a2) {
        if (act == null) return;
        lastPlayerArg1 = a1;
        lastPlayerArg2 = a2;
        lastPlayerTarget = a2 > 0 ? a2 : a1;
        log("player action id=" + act.getId() + " target=" + lastPlayerTarget
                + " arg1=" + a1 + " arg2=" + a2);
        if (transferActive() && isStopAction(act)) {
            abortQueue("player action STOP id=" + act.getId());
            if (hud != null) hud.consoleOutput(">>> EZBulk transfer stopped");
        }
    }

    private static void registerActionHook(String className, String methodName, String descriptor) {
        try {
            HookManager.getInstance().registerHook(
                    className, methodName, descriptor,
                    () -> (proxy, m, args) -> {
                        try {
                            PlayerAction act = null;
                            long first = -1L;
                            long second = -1L;
                            int longs = 0;
                            if (args != null) {
                                for (int i = 0; i < args.length; i++) {
                                    if (args[i] instanceof PlayerAction) act = (PlayerAction) args[i];
                                    else if (args[i] instanceof Long) {
                                        longs++;
                                        if (longs == 1) first = (Long) args[i];
                                        else if (longs == 2) second = (Long) args[i];
                                    }
                                }
                            }
                            if (act != null) rememberPlayerAction(act, first, second);
                        } catch (Exception ignored) {}
                        return m.invoke(proxy, args);
                    }
            );
            log(">>> Hooked " + className + "." + methodName);
        } catch (Exception e) {
            log(">>> Could not hook " + className + "." + methodName + ": " + e.getMessage());
        }
    }

    private static void hookSendMove(String className) {
        try {
            HookManager.getInstance().registerHook(
                    className,
                    "sendMoveSomeItems",
                    "(J[J)V",
                    () -> (proxy, m, args) -> {
                        if (isMoving) return m.invoke(proxy, args);
                        try {
                            if (interceptSendMove(args)) return null;
                        } catch (Exception e) {
                            log("intercept sendMove: " + e);
                            if (transferActive()) return null;
                        }
                        // One vanilla send can pass through several hooked
                        // connection classes. Only inspect the outer call.
                        isMoving = true;
                        try {
                            return m.invoke(proxy, args);
                        } finally {
                            isMoving = false;
                        }
                    }
            );
            log(">>> Hooked " + className + ".sendMoveSomeItems(J[J)V");
        } catch (Exception e) {
            log(">>> Could not hook " + className + ".sendMoveSomeItems: " + e.getMessage());
        }
    }

    /**
     * World-target drag path (dropping directly onto a 3D altar, forge, crate, etc.).
     * Wurm bypasses InventoryListComponent.itemDropped here and calls
     * sendMoveSomeItems directly, so v1.5 never recorded plain-vs-modified policy.
     */
    private static void hookWorldDrop() {
        try {
            HookManager.getInstance().registerHook(
                    "com.wurmonline.client.renderer.gui.HeadsUpDisplay",
                    "dropItemWorld",
                    "(Lcom/wurmonline/client/renderer/gui/DraggableComponent;)Z",
                    () -> (proxy, m, args) -> {
                        return invokePlayerDrop(proxy, m, args, 0);
                    }
            );
            log(">>> Hooked HeadsUpDisplay.dropItemWorld");
        } catch (Throwable t) {
            log(">>> Could not hook HeadsUpDisplay.dropItemWorld: " + t.getMessage());
        }
    }

    private static Object invokePlayerDrop(Object proxy, Method method, Object[] args, int nodeIndex)
            throws Throwable {
        if (isMoving || playerDrop != null || args == null || args.length <= nodeIndex) {
            return method.invoke(proxy, args);
        }
        playerDrop = new PlayerDrop(args[nodeIndex]);
        try {
            try {
                if (!transferActive()) {
                    if (nodeIndex == 0) {
                        recordPlayerDragQuestionPolicy();
                        lastDragNode = playerDrop.node;
                    } else {
                        onItemDropped(proxy, args);
                    }
                }
            } catch (Exception e) {
                log("observe drag: " + e);
            }
            // Let Wurm resolve the actual destination and selected IDs.
            // handleDrop or sendMoveSomeItems captures them before transmission.
            return method.invoke(proxy, args);
        } finally {
            playerDrop = null;
        }
    }

    private static void hook(String className, String method, String desc, final int kind) {
        try {
            HookManager.getInstance().registerHook(
                    className, method, desc,
                    () -> (proxy, m, args) -> {
                        if (kind == 1 || kind == 4) return invokePlayerDrop(proxy, m, args, 2);
                        try {
                            boolean handled = false;
                            if (kind == 2) handled = onHandleDrop(args);
                            else if (kind == 3) handled = onItemDroppedAmount(args);
                            if (handled) return null;
                        } catch (Exception e) {
                            log("hook error " + method + ": " + e.getMessage());
                        }
                        return m.invoke(proxy, args);
                    }
            );
            log(">>> Hooked " + className + "." + method + desc);
        } catch (Exception e) {
            log(">>> Could not hook " + className + "." + method + ": " + e.getMessage());
        }
    }

    private static void hookConsoleInput(String method, String desc) {
        try {
            HookManager.getInstance().registerHook(
                    "com.wurmonline.client.console.WurmConsole",
                    method, desc,
                    () -> (proxy, m, args) -> {
                        try {
                            if (args != null && args.length > 0 && args[0] instanceof String) {
                                String cmd = (String) args[0];
                                String[] data = (args.length > 1 && args[1] instanceof String[])
                                        ? (String[]) args[1] : new String[0];
                                if (debug && transferActive()) log("console: " + cmd);
                                handleInput(cmd, data);
                            }
                        } catch (Exception ignored) {}
                        return m.invoke(proxy, args);
                    }
            );
            log(">>> Hooked WurmConsole." + method + desc);
        } catch (Exception e) {
            log(">>> Could not hook WurmConsole." + method + ": " + e.getMessage());
        }
    }

    // ==================== COMMANDS ====================
    public static boolean handleInput(final String cmd, final String[] data) {

        String cleanCmd = cmd.startsWith("/") ? cmd.substring(1) : cmd;

        if (isVanillaStopCommand(cleanCmd)) {
            if (transferActive()) {
                abortQueue(cleanCmd);
                if (hud != null) hud.consoleOutput(">>> EZBulk transfer stopped");
            }
            return false;
        }

        if (cleanCmd.equalsIgnoreCase("ezbulk")) {
            String msg = "EZBulk v" + VERSION
                    + " | debug=" + debug
                    + " | selective_wood=" + onOff(selectiveWood)
                    + " selective_wood_scrap=" + onOff(selectiveWoodScrap)
                    + " selective_sprout=" + onOff(selectiveSprout)
                    + " all_meat=" + onOff(allMeat)
                    + " | CTRL+drag = one stack. SHIFT+drag = every QL group."
                    + " CTRL+SHIFT+drag = every item in that container.";
            log(msg);
            if (hud != null) hud.consoleOutput(">>> " + msg);
            return true;
        }

        if (cleanCmd.equalsIgnoreCase("ezbulk_debug")) {
            debug = !debug;
            String msg = debug ? "Debug mode ENABLED" : "Debug mode DISABLED";
            if (debug) clearAndLog(">>> EZBulk v" + VERSION + " – " + msg);
            if (hud != null) hud.consoleOutput(">>> " + msg);
            return true;
        }

        if (cleanCmd.equalsIgnoreCase("ezbulk_stop")
                || cleanCmd.equalsIgnoreCase("ezbulk_cancel")) {
            abortQueue("player /ezbulk_stop");
            if (hud != null) hud.consoleOutput(">>> EZBulk transfer stopped");
            return true;
        }

        if (cleanCmd.equalsIgnoreCase("ezbulk_reload")) {
            loadProperties();
            String msg = "Reloaded mods/ezbulk.properties"
                    + " | selective_wood=" + onOff(selectiveWood)
                    + " selective_wood_scrap=" + onOff(selectiveWoodScrap)
                    + " selective_sprout=" + onOff(selectiveSprout)
                    + " all_meat=" + onOff(allMeat)
                    + " container_types=" + formatTypeIds(containerTypes);
            if (hud != null) hud.consoleOutput(">>> " + msg);
            log(msg);
            return true;
        }

        return false;
    }

    private static String onOff(boolean v) {
        return v ? "on" : "off";
    }

    private static String firstProp(Properties props, String... keys) {
        if (props == null || keys == null) return null;
        for (int i = 0; i < keys.length; i++) {
            String v = props.getProperty(keys[i]);
            if (v != null && !v.trim().isEmpty()) return v;
        }
        return null;
    }

    private static boolean parseOnOff(String raw, boolean fallback) {
        if (raw == null) return fallback;
        String v = raw.trim().toLowerCase();
        if (v.equals("on") || v.equals("true") || v.equals("yes") || v.equals("1")) return true;
        if (v.equals("off") || v.equals("false") || v.equals("no") || v.equals("0")) return false;
        return fallback;
    }

    private static void parseTypeIds(String raw, java.util.Set<Integer> dest) {
        dest.clear();
        if (raw == null || raw.trim().isEmpty()) return;
        String[] parts = raw.split("[,;\\s]+");
        for (int i = 0; i < parts.length; i++) {
            String p = parts[i].trim();
            if (p.isEmpty()) continue;
            try {
                dest.add(Integer.valueOf(Integer.parseInt(p)));
            } catch (NumberFormatException ignored) {}
        }
    }

    private static String formatTypeIds(java.util.Set<Integer> ids) {
        if (ids == null || ids.isEmpty()) return "(none)";
        StringBuffer sb = new StringBuffer();
        java.util.List<Integer> sorted = new ArrayList<Integer>(ids);
        java.util.Collections.sort(sorted);
        for (int i = 0; i < sorted.size(); i++) {
            if (i > 0) sb.append(",");
            sb.append(sorted.get(i));
        }
        return sb.toString();
    }

    private static void loadProperties() {
        selectiveWood = false;
        selectiveWoodScrap = false;
        selectiveSprout = false;
        allMeat = true;
        applyDefaultContainerTypes();
        File configFile = new File("mods/ezbulk.properties");
        if (!configFile.exists()) {
            log("mods/ezbulk.properties not found – using built-in container_types");
            return;
        }
        try {
            FileInputStream fis = new FileInputStream(configFile);
            Properties props = new Properties();
            props.load(fis);
            fis.close();
            selectiveWood = parseOnOff(firstProp(props,
                    "selective_wood", "selective_logs", "selective_log"), false);
            selectiveWoodScrap = parseOnOff(firstProp(props,
                    "selective_wood_scrap", "selective_scrap"), false);
            selectiveSprout = parseOnOff(firstProp(props,
                    "selective_sprout", "selective_sprouts"), false);
            allMeat = parseOnOff(props.getProperty("all_meat"), true);
            String rawTypes = firstProp(props, "container_types", "extra_container_types");
            if (rawTypes != null && !rawTypes.trim().isEmpty()) {
                parseTypeIds(rawTypes, containerTypes);
            }
            log("properties selective_wood=" + onOff(selectiveWood)
                    + " selective_wood_scrap=" + onOff(selectiveWoodScrap)
                    + " selective_sprout=" + onOff(selectiveSprout)
                    + " all_meat=" + onOff(allMeat)
                    + " container_types=" + formatTypeIds(containerTypes));
        } catch (Exception e) {
            log("WARNING: Could not load properties: " + e.getMessage());
        }
    }

    // ==================== PROPERTIES ====================
    @Override
    public void init() {
        debug = false;
        loadProperties();

        try {
            HookManager.getInstance().registerHook(
                    "com.wurmonline.client.renderer.gui.HeadsUpDisplay",
                    "init", "(II)V",
                    () -> (proxy, method, args) -> {
                        method.invoke(proxy, args);
                        if (hud != proxy) resetTransfer();
                        hud = (HeadsUpDisplay) proxy;
                        return null;
                    }
            );

            hookWorldDrop();

            hook("com.wurmonline.client.renderer.gui.InventoryListComponent",
                    "itemDropped",
                    "(IILcom/wurmonline/client/renderer/gui/DraggableComponent;)V", 1);
            hook("com.wurmonline.client.renderer.gui.InventoryListComponent",
                    "handleDrop", "(J[J)V", 2);
            hook("com.wurmonline.client.renderer.gui.InventoryListComponent",
                    "itemDroppedAmount",
                    "(Lcom/wurmonline/client/renderer/gui/InventoryListComponent$InventoryTreeListItem;JI)V", 3);

            hook("com.wurmonline.client.renderer.gui.InventoryContainerWindow",
                    "itemDropped",
                    "(IILcom/wurmonline/client/renderer/gui/DraggableComponent;)V", 1);
            hook("com.wurmonline.client.renderer.gui.InventoryContainerWindow",
                    "handleInventoryTreeListItemDropped",
                    "(IILcom/wurmonline/client/renderer/gui/InventoryListComponent$InventoryTreeListItem;)V", 4);

            HookManager.getInstance().registerHook(
                    "com.wurmonline.client.console.WurmConsole",
                    "handleDevInput", "(Ljava/lang/String;[Ljava/lang/String;)Z",
                    () -> (proxy, method, args) -> {
                        if (handleInput((String) args[0], (String[]) args[1])) return true;
                        return method.invoke(proxy, args);
                    }
            );

            hookConsoleInput("handleInput", "(Ljava/lang/String;)Z");
            hookConsoleInput("handleInput", "(Ljava/lang/String;[Ljava/lang/String;)Z");
            hookConsoleInput("handleInput", "(Ljava/lang/String;)V");
            hookConsoleInput("execute", "(Ljava/lang/String;)V");
            hookConsoleInput("execute", "(Ljava/lang/String;)Z");
            hookConsoleInput("runCommand", "(Ljava/lang/String;)V");

            try {
                HookManager.getInstance().registerHook(
                        "com.wurmonline.client.renderer.gui.HeadsUpDisplay",
                        "addComponent",
                        "(Lcom/wurmonline/client/renderer/gui/WurmComponent;)Z",
                        () -> (proxy, method, args) -> {
                            Object added = method.invoke(proxy, args);
                            try {
                                if (args != null && args.length > 0 && args[0] != null) {
                                    String cn = args[0].getClass().getSimpleName();
                                    if (cn.toLowerCase().contains("mainmenu")
                                            || cn.toLowerCase().contains("optionswindow")) {
                                        if (transferActive()) {
                                            abortQueue("HUD " + cn);
                                        }
                                    } else if (Boolean.TRUE.equals(added)) {
                                        onAmountWindowAdded(args[0]);
                                    }
                                }
                            } catch (Exception e) {
                                log("addComponent: " + e.getMessage());
                            }
                            return added;
                        }
                );
                log(">>> Hooked HeadsUpDisplay.addComponent(WurmComponent)Z");
            } catch (Exception e) {
                log(">>> Could not hook addComponent: " + e.getMessage());
            }

            try {
                HookManager.getInstance().registerHook(
                        "com.wurmonline.client.game.World",
                        "tick", "()V",
                        () -> (proxy, method, args) -> {
                            tickSeen = true;
                            Object result = method.invoke(proxy, args);
                            try {
                                onTransferTick();
                            } catch (Exception e) {
                                abortQueue("transfer tick failed: " + e);
                            }
                            return result;
                        }
                );
                log(">>> Hooked World.tick for transfer queue and ESCAPE stop");
            } catch (Exception e) {
                log(">>> Could not hook World.tick: " + e.getMessage());
            }

            registerActionHook(
                    "com.wurmonline.client.renderer.gui.HeadsUpDisplay",
                    "sendAction",
                    "(Lcom/wurmonline/shared/constants/PlayerAction;J)V");
            registerActionHook(
                    "com.wurmonline.client.renderer.gui.HeadsUpDisplay",
                    "sendPopupAction",
                    "(Lcom/wurmonline/shared/constants/PlayerAction;)V");
            registerActionHook(
                    "com.wurmonline.client.game.World",
                    "sendLocalAction",
                    "(Lcom/wurmonline/shared/constants/PlayerAction;)V");
            registerActionHook(
                    "com.wurmonline.client.game.World",
                    "sendHoveredAction",
                    "(Lcom/wurmonline/shared/constants/PlayerAction;)V");
            registerActionHook(
                    "com.wurmonline.client.comm.SimpleServerConnectionClass",
                    "sendSingleAction",
                    "(JJLcom/wurmonline/shared/constants/PlayerAction;)V");
            registerActionHook(
                    "com.wurmonline.client.comm.SimpleServerConnectionClass",
                    "sendAction",
                    "(J[JLcom/wurmonline/shared/constants/PlayerAction;)V");

            hookSendMove("com.wurmonline.client.comm.ServerConnection");
            hookSendMove("com.wurmonline.client.comm.ServerConnectionClass");
            hookSendMove("com.wurmonline.client.comm.SimpleServerConnectionClass");

            try {
                HookManager.getInstance().registerHook(
                        "com.wurmonline.client.renderer.gui.ChatPanelComponent",
                        "addText",
                        "(Ljava/lang/String;Ljava/lang/String;FFFZ)V",
                        () -> (proxy, method, args) -> {
                            try {
                                String context = (String) args[0];
                                String message = (String) args[1];
                                if (context != null && context.equalsIgnoreCase(":Event") && message != null) {
                                    onEventText(message);
                                }
                            } catch (Throwable ignored) {}
                            return method.invoke(proxy, args);
                        }
                );
                log(">>> Hooked ChatPanelComponent.addText :Event");
            } catch (Exception e) {
                log(">>> Could not hook ChatPanelComponent.addText: " + e.getMessage());
            }

            log(">>> Initialization complete");
        } catch (Throwable e) {
            log("Init error: " + e.getMessage());
        }
    }

    @Override
    public void preInit() {}
}
