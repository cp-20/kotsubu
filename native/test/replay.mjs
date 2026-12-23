// replay.mjs DIRECTORY: repeat the runs that prove.py has written there with the
// compiled functions in this engine. This checks the formulas of symbolic.py.
import { readFileSync } from 'node:fs';

const [directory] = process.argv.slice(2);
const runs = JSON.parse(readFileSync(`${directory}/runs.json`));
const modules = {};
for (const { subject, name, arguments: values, before, after } of runs) {
  const module = (modules[subject] ??= new WebAssembly.Module(readFileSync(`${directory}/${subject}.wasm`)));
  const imports = {};
  for (const { module: from, name } of WebAssembly.Module.imports(module)) (imports[from] ??= {})[name] = () => 0;
  const { exports } = new WebAssembly.Instance(module, imports);
  const memory = new Uint8Array(exports.memory.buffer);
  for (const [address, value] of before) memory[address] = value;
  exports[name](...values);
  for (const [address, value] of after) {
    if (memory[address] !== value) {
      throw new Error(`${name}(${values}) stores ${memory[address]} at ${address}, but its formula is ${value}`);
    }
  }
}
console.log(`${runs.length} runs of these functions give the same results in this engine.`);
