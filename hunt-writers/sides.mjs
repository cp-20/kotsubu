import assert from 'node:assert/strict';
import { codec } from '../dist/engine/node.mjs';
import { convert as attempt } from '../dist/engine/core.mjs';
import raster from '../dist/wasm/raster.mjs';
import { rgba, reference, compare, chunks } from './helpers.mjs';
const engine=await codec('raster',raster)();
const [from=1,step=1,to=8192]=process.argv.slice(2).map(Number);
let batch=[],sides=0,files=0,pixels=0,lossy=0,lossless=0;
function flush(){
    const read=reference(batch.map(r=>r.file));
    for(const [i,{name,w,h,source,jobs}] of batch.entries()){
        const {file:f}=batch[i],r=read[i];
        pixels+=w*h;files++;
        if(f.format==='webp'){
            const full=chunks(f.data).some(([n])=>n==='VP8L');
            if(full)lossless++;else lossy++;
            if(f.q===100)assert(full,name);
            compare(r.data,source,w,full?'visible':'alpha',name);
        }else if(f.format==='png'){
            chunks(f.data);
            compare(r.data,source,w,'visible',name);
        }else {
            assert.equal(r.flags,Number(f.format==='jpeg'));
            if(f.format==='baseline-jpeg')compare(r.data,read[i-1].data,w,'all',name);
        }
    }
    batch=[];
}
for(let n=from;n<=to;n+=step){
    for(let vertical=0;vertical<2;vertical++){
        const w=vertical?1:n,h=vertical?n:1;
        const q=(n*37+vertical*53)%100+1;
        const kind=(n*23+vertical*7)%9;
        const source=rgba(w,h,(x,y,i)=>{
            const a=(i*53+n)&255;
            switch(kind){
                case 0:return [55,129,255,i===n-1?0:255];
                case 1:return [255,23,7,a];
                case 2:return [i,i,i,255];
                case 3:return [0,0,0,0];
                case 4:return [i*7,i*11,i*29,i%53?255:1];
                case 5:return [i*97,i>>2,i^(i>>8),255];
                case 6:return [65,192,0,i%2?0:255];
                case 7:return [0,a,255,i%4?255:127];
                case 8:return [i,i>>8,i*33,i>>5];
            }
        });
        const list=[['jpeg',q],['baseline-jpeg',q],['png',q],['webp',q],['webp',100]];
        for(const [format,quality] of list){
            const name=[w,h,format,quality].join('-');
            const r=attempt(engine,source,'',{width:0,height:0,format,quality},0,{width:w,height:h});
            assert(!r.status,name+' '+r.status);
            assert.equal(r.frames,1,name);
            assert.equal(r.width,w,name);assert.equal(r.height,h,name);
            const file={data:Buffer.from(r.data),format,w,h,q:quality};
            batch.push({name,w,h,file,source});
        }
        if(batch.length>=200)flush();
        sides++;
    }
}
if(batch.length)flush();
console.log({from,step,to,sides,files,pixels,lossy,lossless});
