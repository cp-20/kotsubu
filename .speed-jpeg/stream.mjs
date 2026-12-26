import { readFileSync,writeFileSync } from "node:fs";
import { pictures,folder } from "../bench/pictures.mjs";
import assert from "node:assert/strict";

function blocks(data,id) {
    const f=Buffer.from(data);
    const t={}, meta=[], scan=[];
    let start, w, h;
    for(let at=2; at<f.length; ) {
        assert.equal(f[at++],255);
        while(f[at]===255) at++;
        const m=f[at++], len=f.readUInt16BE(at);
        if(m===0xc2 || m===0xdd || !(len>=2)) return;
        if (m===0xc0||m===0xc1) {
            h=f.readUInt16BE(at+3); w=f.readUInt16BE(at+5);
            for(let i=0;i<f[at+7];++i) {
                const pos=at+8+3*i,rep=f[pos+1];
                meta.push({id:f[pos], x:rep>>4, y:rep&15});
            }
        }
        if(m===0xc4) {
            for (let q=at+2;q<at+len;) {
                const lut=t[f[q++]]=new Int32Array(65536);
                let pt=0,k=q+16;
                for (let n=1;n<=16;n++) for(let z=0;z<f[q+n-1];z++) {
                    const span=1<<(16-n);
                    lut.fill(n+(f[k++]<<5),pt,pt+span); pt+=span;
                }
                q=k;
            }
        }
        if(m===0xda) {
            start=at+len;
            if (f[at+2]!==meta.length) return;
            for (let i=0;i<meta.length;++i) {
                const p=meta.find(x=>x.id===f[at+3+2*i]), tab=f[at+4+2*i];
                for(let k=0;k<p.x*p.y;k++) scan.push({dc:t[tab>>4],ac:t[16|(tab&15)],component:i});
            }
            break;
        }
        at+=len;
    }
    if(!start) return;
    let j=0;
    for(let i=start;i<f.length;i++) {
        if(f[i]===255 && f[i+1]!==0) break;
        f[j++]=f[i];
        if(f[i]===255) i++;
    }
    f.fill(255,j,j+4);
    const n=Math.ceil(w/(8*Math.max(...meta.map(o=>o.x)))) * Math.ceil(h/(8*Math.max(...meta.map(o=>o.y))));
    const tag={id,parts:scan.length,n:w*h,w,blocks:n*scan.length,data:j,bits:0,codes:0,eob:0,whole:0,dc:0,ac:0,last0:0,
        fewlong:0,first4:0,first24:0,q4:0,q24:0,late:0,slow:0,after:0,pairs12:0,pairs16:0,tiny:0,
        rounds2:0,rounds3:0,rounds4:0,rounds5:0,turn13:0,turn14:0,turn15:0,turn16:0,calls:0,
        plain:0,empty:0,nosignal:0,gray:0,long12:0,long13:0,long14:0,indirect:0};
    let place=0;
    const get=()=>{
        const a=place>>>3;
        return ((f[a]<<16|f[a+1]<<8|f[a+2])>>>(8-(place&7)))&65535;
    };
    const size=new Uint8Array(64), head=new Uint8Array(64), step=new Uint8Array(64);
    for(let block=0;block<tag.blocks;block++) {
        const {dc,ac}=scan[block%scan.length];
        const first=place;
        if(block%scan.length===scan.length-2) tag.pair=first;
        const d=dc[get()];
        assert(d);
        head[0]=d&31; size[0]=d>>5; step[0]=1;
        tag.long12+=head[0]+size[0]>12;
        tag.long13+=head[0]+size[0]>13;
        tag.long14+=head[0]+size[0]>14;
        if(block%(scan.length*64)===0)tag.new=1;
        if(tag.new&&head[0]+size[0]>13) { tag.indirect++; tag.new=0 }
        place+=head[0]+size[0];tag.dc+=head[0]+size[0];
        let m=1,k=1;
        while(k<64) {
            const a=ac[get()];
            if (!a) throw Error(id+" at "+place);
            const n=a&31,sz=(a>>5)&15,run=a>>9,end=!sz&&run<15;
            head[m]=n; size[m]=sz; step[m++]=end?0:run+1;
            place+=n+sz;
            tag.ac+=n+sz;
            if(k<=4) {tag.first4++;tag.q4+=n+sz>12 && sz && k+run<=4?1:0}
            if(k<=24) {tag.first24++;tag.q24+=n+sz>11?1:0}
            else {tag.after++;tag.late+=n>12?1:0}
            if (end) {tag.eob++;break}
            k+=run+1;
        }
        tag.whole+=k===64?1:0;
        tag.last0+=k===1?1:0;
        tag.tiny+=place-first<=12?1:0;
        if(block%scan.length===scan.length-2) {
            tag.empty=(k===1);tag.gray=(k===1&&!size[0]);
        }
        if(block%scan.length===scan.length-1) {
            tag.pairs12+=place-tag.pair<=12?1:0;
            tag.pairs16+=place-tag.pair<=16?1:0;
            tag.plain+=tag.empty&&(k===1)?1:0;
            tag.nosignal+=tag.gray&&k===1&&!size[0]?1:0;
        }
        tag.codes+=m;
        for(let win=12;win<=16;win++) {
            let q=0,consumed=0,passed=0;
            for(let z=0;z<m;z++) {
                const s=step[z], h=head[z], len=h+size[z];
                if (h>win) {
                    q+=1+(consumed?1:0); consumed=0;passed=0;
                    if(win===12) tag.slow++;
                } else if(h+consumed>win || passed+s>21 || len+consumed>22) {
                    q++;consumed=len;passed=s;
                } else {consumed+=len;passed+=s}
            }
            if(consumed)q++;
            if(win===12) {
                tag.calls+=q;
                tag.rounds2+=Math.ceil(q/2);tag.rounds3+=Math.ceil(q/3);tag.rounds4+=Math.ceil(q/4);tag.rounds5+=Math.ceil(q/5);
            } else tag["turn"+win]+=Math.ceil(q/3);
        }
    }
    tag.bits=place;
    assert(j*8-place>=0&&j*8-place<=7);
    return tag;
}
const raw=[];
for(const r of pictures.filter(x=>x.group==="large"&&x.width>=900)) {
    const b=blocks(readFileSync(folder+r.file),r.id);
    if(b) raw.push(b);
}
writeFileSync("build/stream.json",JSON.stringify(raw));
if(process.env.DC) {
    for(const b of raw.filter(q=>q.w>=1440).sort((a,b)=>b.blocks-a.blocks)) {
        const pct=(x)=>(100*x/b.blocks).toFixed(3);
        console.log(b.id.slice(-3),b.parts,b.w,pct(b.long12),pct(b.long13),pct(b.long14),pct(b.indirect*64*b.parts));
    }
    process.exit(0);
}
if(process.env.PAIRS) {
    for(const b of raw.filter(q=>q.w>=1440).sort((a,b)=>b.blocks-a.blocks)) {
        const pct=(x)=>(100*x/b.rounds3).toFixed(2);
        console.log(b.id.slice(-3),b.parts,b.w,b.blocks,pct(b.nosignal),pct(b.plain),pct(b.pairs12),pct(b.pairs16));
    }
    process.exit(0);
}
console.log("id parts bits/block codes/block calls/block rounds/block end/full/tiny % both12 % extra>12% first4, >11% first24, ac>12% after24; rounds% at win13/14/15/16 vs 12");
for(const b of raw.sort((a,b)=>b.data-a.data).slice(0,30)){
    const dv=(a,d=b.blocks)=>(a/d).toFixed(2),pct=(a,d=b.blocks)=>dv(100*a,d);
    console.log(b.id.slice(-3),b.parts,dv(b.bits),dv(b.codes),dv(b.calls),dv(b.rounds3),pct(b.last0),pct(b.whole),pct(b.tiny),pct(b.pairs12,b.blocks/b.parts),pct(b.q4,b.first4),pct(b.q24,b.first24),pct(b.late,b.after),...[13,14,15,16].map(k=>pct(b["turn"+k],b.rounds3)));
}

