import { readFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
function functions(file) {
    const {status,stdout}=spawnSync(process.argv[2],[file+'.wasm'],{maxBuffer:128<<20,encoding:'utf8'});
    if(status)throw Error('wasm-dis');
    const symbols=readFileSync(file+'.mjs.symbols','utf8').split('\n');
    const names=new Map(symbols.map(line=>line.split(/:(.*)/s).slice(0,2)));
    const imports=stdout.match(/^ \(import .*\(func /gm)?.length??0;
    const found=new Map();
    for(const [,i,body] of stdout.matchAll(/^ \(func \$(\S+) (.*?)^ \)/gms)){
        const name=/^\d+$/.test(i)?names.get(String(imports+Number(i))):i;
        found.set(name,body);
    }
    return found;
}
const a=functions('build/hunt/old'),b=functions('build/wasm/raster');
const count=s=>s?.match(/^ +\(/gm)?.length??0;
console.log('Compared',a.size,'to',b.size,'functions');
const diff=[...new Set([...a.keys(),...b.keys()])].filter(name=>a.get(name)!==b.get(name));
for(const name of diff.slice(0,45))console.log(name,count(a.get(name)),count(b.get(name)));
console.log('Changed functions',diff.length);
