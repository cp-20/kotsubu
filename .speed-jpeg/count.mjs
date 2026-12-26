import { readFileSync } from "node:fs";
for (const fn of process.argv.slice(2)) {
    const raw=readFileSync(fn,"utf8");
    const lines=raw.split("\n").flatMap(x=>{
        const v=x.match(/^0x[\da-f]+\s+([\da-f]+)\s+[\da-f]+\s+(?:REX\.W )?(\S+)\s*(.*)$/);
        return v ? [{at:parseInt(v[1],16),op:v[2],args:v[3]}] : [];
    });
    const loops=[];
    for(const [j,x] of lines.entries()) {
        if (x.op==="ret") break;
        if (!x.op.startsWith("j") || x.op==="jmp") continue;
        const m=x.args.match(/<\+0x([\da-f]+)>/);
        if (!m) continue;
        const at=parseInt(m[1],16);
        const start=lines.findIndex(r=>r.at===at);
        if (start<0||start>=j) continue;
        const body=lines.slice(start,j+1);
        const ops=[...new Set(body.map(r=>r.op))].map(k=>[k,body.filter(v=>v.op===k).length]).sort((a,b)=>b[1]-a[1]);
        loops.push({start:at.toString(16),end:x.at.toString(16),n:body.length,stack:body.filter(r=>r.args.includes("[rbp")).length,
            checks:body.filter(r=>r.op==="jnc").length,main:ops.slice(0,6).map(k=>k.join("=")).join(" ")});
    }
    const slots=raw.match(/stack slots = (\d+)/)?.[1];
    console.log(fn,slots,"slots",JSON.stringify(loops.sort((a,b)=>b.n-a.n).slice(0,2)));
}
