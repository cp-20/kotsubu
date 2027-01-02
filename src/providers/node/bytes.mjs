// What goes from thread to thread has buffers in the place of bytes. In Deno 2.7, a Uint8Array with a megabyte takes 80 ms, and much memory, but its buffer less than one.
// In Node.js and Bun, both are about the same.
function change(message, how) {
    const other = { ...message };
    for (const name of ["input", "head", "piece"]) if (other[name]) other[name] = how(other[name]);
    if (other.result?.data) other.result = { ...other.result, data: how(other.result.data) };
    return other;
}
/** The same message for postMessage(). `moved` are the buffers that go along. Of any other one, only the part that somebody needs is copied. */
export const packed = (message, moved = []) => change(message, bytes => {
    const { buffer, byteOffset: at, length } = bytes;
    // slice() of a Buffer makes no copy.
    return length === buffer.byteLength || moved.includes(buffer) ? { buffer, at, length } : { buffer: new Uint8Array(bytes).buffer, at: 0, length };
});
export const unpacked = message => change(message, ({ buffer, at, length }) => new Uint8Array(buffer, at, length));
