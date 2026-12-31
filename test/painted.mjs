// A file only depends on the input and the options, and not on what was in the memory before. Mistakes with variables that have no value yet
// are hard to see: the memory of a new instance is zero, and later it often has values like those of the last picture. MemorySanitizer finds
// them in other programs, but it doesn't exist for WebAssembly. So this writes a value to all memory that nobody uses, before a conversion.
// A stack has at least this size, see -sSTACK_SIZE in native/. Only that of the library for HEIC isn't known here.
const STACK = 512 << 10, HEAP = 6 << 20, instances = [], Instance = WebAssembly.Instance;

// All instances from now on that have a memory of their own
export function watch() {
    WebAssembly.Instance = class extends Instance {
        constructor(...rest) {
            super(...rest);
            if (this.exports.memory && this.exports.malloc) instances.push(new WeakRef(this.exports));
        }
    };
}

/** Write this byte to the stacks of all instances, which are empty between two calls, and to a large free block of their heaps. */
export function paint(value) {
    let painted = 0;
    for (const instance of instances) {
        const { memory, malloc, free, ...others } = instance.deref() ?? {};
        if (!memory) continue;
        const top = others.__stack_pointer?.value ?? others.emscripten_stack_get_current?.();
        if (top !== undefined) new Uint8Array(memory.buffer, top - STACK, STACK).fill(value);
        const at = malloc(HEAP) >>> 0;
        if (!at) continue;
        new Uint8Array(memory.buffer, at, HEAP).fill(value);
        free(at);
        painted++;
    }
    return painted;
}

/** The results of this work after each of three values. They have to be the same. The middle one looks like a color, so no large error hides it. */
export async function paintedResults(work) {
    const results = [];
    for (const value of [0, 128, 255]) {
        paint(value);
        results.push(await work());
    }
    return results;
}
