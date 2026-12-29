/* Report all requests for memory to JavaScript, for memory.mjs. The address
 * sanitizer calls the first two functions. realloc() is a new block for it. */
#include "../careful.h"
#include "../planned.h"
#include <emscripten/em_js.h>
#include <stddef.h>

EM_JS(void, report_request, (void *block, size_t size), {
	if (Module["onRequest"])
		Module["onRequest"](block, size);
});

EM_JS(void, report_free, (void *block), {
	if (Module["onFree"])
		Module["onFree"](block);
});

EM_JS(void, report_optional, (int now), {
	if (Module["onOptional"])
		Module["onOptional"](now);
});

EM_JS(void, report_writing, (void), {
	if (Module["onWriting"])
		Module["onWriting"]();
});

EM_JS(void, name_request, (const char *entry), {
	if (Module["onName"])
		Module["onName"](UTF8ToString(entry));
});

void
__sanitizer_malloc_hook(void *block, size_t size)
{
	report_request(block, size);
}

void
__sanitizer_free_hook(void *block)
{
	report_free(block);
}

/* refuse.c has the other one if both are there. */
#ifdef RECORDS_TOO
void record_optional(int now);
#define optional_requests record_optional
#endif
void
optional_requests(int now)
{
	report_optional(now);
}

void
writing_starts(void)
{
	report_writing();
}
