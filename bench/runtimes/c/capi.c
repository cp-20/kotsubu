/* The host for the runtimes that have the usual C interface (wasm.h): Wasmtime, Wasmer and WAMR. Compile with -DWASMTIME, -DWASMER or -DWAMR.
 *   host --compile COMPILER MODULE CACHE              compiles (not WAMR: that is wamrc), and writes the compiled code
 *   host CACHE JOBS ROUNDS SKIPPED OUT COMPILER MS    measures with the compiled code; MS is what compiling took */
#ifdef WASMTIME
#include <wasmtime.h>
#elif defined(WASMER)
#include <wasmer.h>
#else
#include <wasm_c_api.h>
#endif
#include "common.h"

struct Host {
	wasm_engine_t *engine;
	wasm_byte_vec_t code;
	wasm_store_t *store;
	wasm_module_t *module;
	wasm_instance_t *instance;
	wasm_extern_vec_t exports;
	wasm_memory_t *memory;
	wasm_func_t *f[FUNCTIONS];
	int results[FUNCTIONS];
};

static uint8_t *
memory_of(Host *h, size_t *size)
{
	*size = wasm_memory_data_size(h->memory);
	return (uint8_t *) wasm_memory_data(h->memory);
}

static void
trapped(wasm_trap_t *trap)
{
	wasm_message_t m;
	if (!trap)
		return;
	wasm_trap_message(trap, &m);
	fprintf(stderr, "trap: %.*s\n", (int) m.size, m.data);
	exit(1);
}

static uint32_t
call(Host *h, int function, int n, const uint32_t *values)
{
	wasm_val_t in[11] = { 0 }, out[1] = { 0 };
	for (int i = 0; i < n; i++)
		in[i].kind = WASM_I32, in[i].of.i32 = values[i];
	wasm_val_vec_t args = { 0 }, results = { 0 };
	args.size = n, args.data = in, results.size = h->results[function], results.data = out;
#ifdef WAMR
	args.num_elems = n, args.size_of_elem = sizeof(wasm_val_t), results.num_elems = 0, results.size_of_elem = sizeof(wasm_val_t);
#endif
	trapped(wasm_func_call(h->f[function], &args, &results));
	return out[0].of.i32;
}

static void
load(Host *h)
{
	h->store = wasm_store_new(h->engine);
#ifdef WAMR
	h->module = wasm_module_new(h->store, &h->code);
#else
	h->module = wasm_module_deserialize(h->store, &h->code);
#endif
	if (!h->module)
		fail("the compiled code isn't accepted");
}

static void
fresh(Host *h)
{
	/* Only the end of a store frees its instances, and in WAMR also ends its modules. */
	if (h->instance) {
		wasm_extern_vec_delete(&h->exports), wasm_instance_delete(h->instance), wasm_module_delete(h->module), wasm_store_delete(h->store);
		load(h);
	}
	wasm_extern_vec_t none = { 0 };
	wasm_exporttype_vec_t types;
	wasm_trap_t *trap = NULL;
#ifdef WAMR
	h->instance = wasm_instance_new_with_args(h->store, h->module, &none, &trap, 1 << 20, 0);
#else
	h->instance = wasm_instance_new(h->store, h->module, &none, &trap);
#endif
	trapped(trap);
	if (!h->instance)
		fail("no instance");
	wasm_instance_exports(h->instance, &h->exports);
	wasm_module_exports(h->module, &types);
	h->memory = NULL;
	memset(h->f, 0, sizeof(h->f));
	for (size_t i = 0; i < types.size; i++) {
		const wasm_name_t *const name = wasm_exporttype_name(types.data[i]);
		/* Some runtimes count the zero at the end. */
		const int length = name->size && !name->data[name->size - 1] ? name->size - 1 : name->size;
		if (length == 6 && !memcmp(name->data, "memory", 6))
			h->memory = wasm_extern_as_memory(h->exports.data[i]);
		for (int k = 0; k < FUNCTIONS; k++)
			if (length == (int) strlen(names[k]) && !memcmp(name->data, names[k], length))
				h->f[k] = wasm_extern_as_func(h->exports.data[i]), h->results[k] = wasm_func_result_arity(h->f[k]);
	}
	if (!h->memory)
		fail("no memory");
	for (int k = 0; k < FUNCTIONS; k++)
		if (!h->f[k])
			fail(names[k]);
	call(h, INITIALIZE, 0, NULL);
}

static void
error_of_the_runtime(wasm_engine_t *engine, const Bytes *b)
{
#ifdef WASMTIME
	wasmtime_module_t *m;
	wasmtime_error_t *const e = wasmtime_module_new(engine, b->data, b->size, &m);
	if (e) {
		wasm_name_t text;
		wasmtime_error_message(e, &text);
		fprintf(stderr, "%.*s\n", (int) text.size, text.data);
	}
#elif defined(WASMER)
	char text[2000] = "";
	wasmer_last_error_message(text, sizeof(text));
	fprintf(stderr, "%s\n", text);
#endif
	(void) engine, (void) b;
	fail("not compiled");
}

int
main(int count, char **args)
{
	const bool compiling = count == 5 && !strcmp(args[1], "--compile");
	if (!compiling && count != 8)
		fail("see the beginning of capi.c");
	const char *const compiler = args[compiling ? 2 : 6];
	wasm_config_t *const config = wasm_config_new();
#ifdef WASMTIME
	const char *const runtime = "Wasmtime " WASMTIME_VERSION;
	wasmtime_config_strategy_set(config, !strcmp(compiler, "winch") ? WASMTIME_STRATEGY_WINCH : WASMTIME_STRATEGY_CRANELIFT);
#elif defined(WASMER)
	const char *const runtime = "Wasmer " WASMER_VERSION;
	/* LLVM isn't in the library, only in the program. What that has compiled runs with any engine. */
	const wasmer_backend_t backend = !strcmp(compiler, "singlepass") ? SINGLEPASS : CRANELIFT;
	wasm_config_set_backend(config, backend);
	wasmer_features_t *const features = wasmer_features_new();
	wasmer_features_simd(features, true), wasmer_features_relaxed_simd(features, true), wasmer_features_bulk_memory(features, true);
	wasm_config_set_features(config, features);
#else
	const char *const runtime = "WAMR " VERSION;
#endif
	wasm_engine_t *const engine = wasm_engine_new_with_config(config);
	if (!engine)
		fail("no engine");
	Host h = { .engine = engine };
	const Bytes b = read_file(args[compiling ? 3 : 1]);
	wasm_byte_vec_new(&h.code, b.size, (const char *) b.data);
	double start = now();
	if (compiling) {
		h.module = wasm_module_new(wasm_store_new(engine), &h.code);
		const double ms = now() - start;
		if (!h.module)
			error_of_the_runtime(engine, &b);
		wasm_byte_vec_t out;
		wasm_module_serialize(h.module, &out);
		FILE *const f = fopen(args[4], "wb");
		if (!f || fwrite(out.data, 1, out.size, f) != out.size || fclose(f))
			fail(args[4]);
		printf("%.1f\n", ms);
		return 0;
	}
	load(&h);
	const double cached = now() - start;
	start = now();
	fresh(&h);
	char name[100];
	snprintf(name, sizeof(name), "%s, %s", runtime, compiler);
	measure(&h, args, name, atof(args[7]), cached, now() - start);
	return 0;
}
