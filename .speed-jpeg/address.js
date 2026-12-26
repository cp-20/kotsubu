edit("jpeg-lanes.h",`#define NARROW_WORD GET "%[x]\\ni64.const %[place]\\ni64.shr_u\\ni32.wrap_i64\\n" TEE "%[k]\\ni32.const 3\\ni32.shr_u\\n" \\
	"i64.load %[data]:p2align=0\\n" GET "%[k]\\ni32.const -8\\ni32.or\\ni64.extend_i32_u\\n`,`#define NARROW_WORD GET "%[x]\\ni64.const %[address]\\ni64.shr_u\\ni32.wrap_i64\\n" \\
	"i64.load %[data]:p2align=0\\n" GET "%[x]\\ni64.const %[place]\\ni64.shr_u\\ni64.const -8\\ni64.or\\n`);
edit("jpeg-lanes.h",'#define NARROW_CONSTANTS [top]','#define NARROW_CONSTANTS [address] "i"(AT_PLACE + 3), [top]');
