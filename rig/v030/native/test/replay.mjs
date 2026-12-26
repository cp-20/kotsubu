// replay.mjs DIRECTORY: repeat the runs that prove.mjs or instructions.mjs has
// written there with the compiled functions in this engine. They have to return
// and store the same numbers, and to leave the rest of the memory alone. This
// checks symbolic.mjs.
import { readFileSync } from 'node:fs';

const [directory] = process.argv.slice(2);
const runs = JSON.parse(readFileSync(`${directory}/runs.json`));
// The proofs use the memory up to here. What is behind the stack at first is
// nothing that a function should know.
const END = 0x160000;
const noise = new Uint8Array(END);
for (let i = 0; i < END; i += 65536) crypto.getRandomValues(noise.subarray(i, i + 65536));
// For each subject, the functions, the memory, and what it has at first
const instances = {};
const start = (subject, stack) => {
  const module = new WebAssembly.Module(readFileSync(`${directory}/${subject}.wasm`));
  const imports = {};
  for (const { module: from, name } of WebAssembly.Module.imports(module)) (imports[from] ??= {})[name] = () => 0;
  const { exports } = new WebAssembly.Instance(module, imports);
  const memory = new Uint8Array(exports.memory.buffer, 0, END), first = memory.slice();
  first.set(noise.subarray(stack[1]), stack[1]);
  return { exports, memory, first };
};
for (const { subject, name, arguments: values, stack, before, after, open, returned } of runs) {
  const { exports, memory, first } = (instances[subject] ??= start(subject, stack));
  memory.set(first);
  for (const [address, value] of before) {
    if (address >= END) throw new Error(`${name}(${values}) has an input at ${address}, but the tests use the memory only up to ${END}`);
    memory[address] = value;
  }
  const expected = memory.slice();
  for (const [address, value] of after) expected[address] = value;
  const result = exports[name](...values);
  if (returned !== null && result >>> 0 !== returned) {
    throw new Error(`${name}(${values}) returns ${result}, but its formula is ${returned}`);
  }
  expected.set(memory.subarray(...stack), stack[0]);
  for (const address of open ?? []) expected[address] = memory[address];
  if (Buffer.compare(memory, expected)) {
    const at = memory.findIndex((value, i) => value !== expected[i]);
    throw new Error(`${name}(${values}) stores ${memory[at]} at ${at}, but its formula is ${expected[at]}`);
  }
}
console.log(`${runs.length} runs of these functions give the same results in this engine.`);
