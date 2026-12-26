edit("jpeg-lanes.h",'#define LANE_WORD GET "%[x]\\ni64.const %[place]\\ni64.shr_u\\ni32.wrap_i64\\n" TEE "%[k]\\ni32.const 3\\ni32.shr_u\\n" \\\n	"i64.load %[data]:p2align=0\\n" GET "%[k]\\ni32.const 7\\ni32.and\\ni64.extend_i32_u\\ni64.rotr\\n" SET "%[w]\\n"',
 '#define LANE_WORD GET "%[x]\\ni64.const %[address]\\ni64.shr_u\\ni32.wrap_i64\\ni64.load %[data]:p2align=0\\n" \\\n	GET "%[x]\\ni64.const %[place]\\ni64.shr_u\\ni64.const 7\\ni64.and\\ni64.rotr\\n" SET "%[w]\\n"');
edit("jpeg-lanes.h",'#define WIDE_CONSTANTS [place]','#define WIDE_CONSTANTS [address] "i"(WIDE_PLACE + 3), [place]');
edit('jpeg-lanes.h','#define NARROW_CONSTANTS [place]','#define NARROW_CONSTANTS [address] "i"(AT_PLACE + 3), [place]');
