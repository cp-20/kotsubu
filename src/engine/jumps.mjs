// The module with the libraries for AVIF needs longjmp(), with which libaom leaves its functions after an
// error. Emscripten compiles that to an exception of JavaScript. A function that setjmp()
// has to protect is called through invoke_…(), which gets its place in the table and its
// arguments.
export function jumps(wasm, exports) {
    const jump = {};
    function invoke(place, ...values) {
        const v = exports(), stack = v.emscripten_stack_get_current();
        try {
            return v.__indirect_function_table.get(place)(...values);
        } catch (error) {
            v._emscripten_stack_restore(stack);
            if (error !== jump) throw error;
            v.setThrew(1, 0);
        }
    }
    const env = { _emscripten_throw_longjmp() { throw jump; } };
    for (const { name } of WebAssembly.Module.imports(wasm))
        if (name.startsWith("invoke_")) env[name] = invoke;
    return { env };
}
