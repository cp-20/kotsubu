/* The host for WasmEdge: host COMPILED JOBS ROUNDS SKIPPED OUT COMPILER MS. wasmedgec has compiled the module, which took MS. */
#include <wasmedge/wasmedge.h>
#include "common.h"

struct Host {
	WasmEdge_ExecutorContext *executor;
	WasmEdge_StoreContext *store;
	WasmEdge_ASTModuleContext *code;
	WasmEdge_ModuleInstanceContext *instance;
	WasmEdge_MemoryInstanceContext *memory;
	WasmEdge_FunctionInstanceContext *f[FUNCTIONS];
	int results[FUNCTIONS];
};

static void
check(WasmEdge_Result r)
{
	if (!WasmEdge_ResultOK(r))
		fail(WasmEdge_ResultGetMessage(r));
}

static uint8_t *
memory_of(Host *h, size_t *size)
{
	*size = WasmEdge_MemoryInstanceGetPageSize(h->memory) << 16;
	return WasmEdge_MemoryInstanceGetPointer(h->memory, 0, *size);
}

static uint32_t
call(Host *h, int function, int n, const uint32_t *values)
{
	WasmEdge_Value in[11], out[1] = { WasmEdge_ValueGenI32(0) };
	for (int i = 0; i < n; i++)
		in[i] = WasmEdge_ValueGenI32(values[i]);
	check(WasmEdge_ExecutorInvoke(h->executor, h->f[function], in, n, out, h->results[function]));
	return WasmEdge_ValueGetI32(out[0]);
}

static void
fresh(Host *h)
{
	if (h->instance)
		WasmEdge_ModuleInstanceDelete(h->instance);
	check(WasmEdge_ExecutorInstantiate(h->executor, &h->instance, h->store, h->code));
	h->memory = WasmEdge_ModuleInstanceFindMemory(h->instance, WasmEdge_StringWrap("memory", 6));
	if (!h->memory)
		fail("no memory");
	for (int k = 0; k < FUNCTIONS; k++) {
		h->f[k] = WasmEdge_ModuleInstanceFindFunction(h->instance, WasmEdge_StringWrap(names[k], strlen(names[k])));
		if (!h->f[k])
			fail(names[k]);
		h->results[k] = WasmEdge_FunctionTypeGetReturnsLength(WasmEdge_FunctionInstanceGetFunctionType(h->f[k]));
	}
	call(h, INITIALIZE, 0, NULL);
}

int
main(int count, char **args)
{
	if (count != 8)
		fail("see the beginning of wasmedge.c");
	WasmEdge_LogSetErrorLevel();
	WasmEdge_ConfigureContext *const config = WasmEdge_ConfigureCreate();
	WasmEdge_ConfigureAddProposal(config, WasmEdge_Proposal_RelaxSIMD);
	WasmEdge_ConfigureSetRunMode(config, WasmEdge_RunMode_AOT);
	WasmEdge_LoaderContext *const loader = WasmEdge_LoaderCreate(config);
	WasmEdge_ValidatorContext *const validator = WasmEdge_ValidatorCreate(config);
	Host h = { .executor = WasmEdge_ExecutorCreate(config, NULL), .store = WasmEdge_StoreCreate() };
	double start = now();
	check(WasmEdge_LoaderParseFromFile(loader, &h.code, args[1]));
	check(WasmEdge_ValidatorValidate(validator, h.code));
	const double cached = now() - start;
	start = now();
	fresh(&h);
	char name[100];
	snprintf(name, sizeof(name), "WasmEdge %s, %s", WasmEdge_VersionGet(), args[6]);
	measure(&h, args, name, atof(args[7]), cached, now() - start);
	return 0;
}
