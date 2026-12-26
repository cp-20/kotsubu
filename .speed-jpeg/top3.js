const L="jpeg-lanes.h";
edit("jpeg-steps.h","AHEAD = 56,","AHEAD = 55,");edit("jpeg-steps.h","MOST_SHIFT = 22, ","MOST_SHIFT = 21, ");
edit("jpeg-coefficients.h","FEW_DC_BITS = 10,","FEW_DC_BITS = 9,");
edit(L,"ENTRY_SHIFT = 2 };","ENTRY_SHIFT = 0 };");
edit(L,"#define NARROW_BEGINS(list) LANE_WORD LANE_SEEN SET","#define NARROW_WORD GET \"%[x]\\ni64.const %[place]\\ni64.shr_u\\ni32.wrap_i64\\n\" TEE \"%[k]\\ni32.const 3\\ni32.shr_u\\n\" \\\n	\"i64.load %[data]:p2align=0\\n\" GET \"%[k]\\ni32.const -8\\ni32.or\\ni64.extend_i32_u\\ni64.rotr\\ni64.const -2\\ni64.and\\n\" SET \"%[w]\\n\"\n#define NARROW_SEEN GET \"%[w]\\ni64.const %[top]\\ni64.shr_u\\ni32.wrap_i64\\n\"\n#define NARROW_BEGINS(list) NARROW_WORD NARROW_SEEN SET");
edit(L,"#define NARROW_LOOK(table) table \"i32.add\\ni64.load32_u 0\\n\"","#define NARROW_LOOK(table) \"i32.const 2\\ni32.shl\\n\" table \"i32.add\\ni64.load32_u 0\\n\"");
edit(L,"__asm__ volatile(LANE_SEEN NARROW_LOOK(LANE_THEN) NARROW_DROP","__asm__ volatile(NARROW_SEEN NARROW_LOOK(LANE_THEN) NARROW_DROP");
edit(L,"__asm__ volatile(LANE_SEEN NARROW_LOOK(LANE_THEN)\n","__asm__ volatile(NARROW_SEEN NARROW_LOOK(LANE_THEN)\n");
edit(L,"#define NARROW_CONSTANTS [place]","#define NARROW_CONSTANTS [top] \"i\"(64 - SEEN_BITS(0)), [place]");
