import { writeFileSync } from 'node:fs';
import { root, rgba, asPng, output, reference, compare, folder } from './helpers.mjs';
import create from '../build/hunt/analyze.mjs';
const m=await create();
const out=folder('gradients');
function analyze(data,w,h){
    const at=m._malloc(data.length);
    Buffer.from(m.HEAPU8.buffer,at,data.length).set(data);
    for(let i=0;i<data.length;i+=4){
        m.HEAPU8[at+i+2]=data[i];
        m.HEAPU8[at+i]=data[i+2];
    }
    const o=m._analyze(at,w,h)/4;
    m._free(at);
    return Array.from(m.HEAPU32.subarray(o,o+20));
}
for(const [w,h] of [[321,193],[256,256],[257,257],[128,512],[513,127],[512,512],[1024,1024]]){
    for(let k=0;k<8;k++){
        const data=rgba(w,h,(x,y)=>{
            const v=x/(w-1),u=y/(h-1);
            const rgb=(a,b,c,d=255)=>[a,b,c,d].map(Math.round);
            switch(k){
                case 0:return rgb(8+240*v,5+220*u,100+100*(v+u)/2);
                case 1:return rgb(255*v,255*u,101);
                case 2:return rgb(255*v,255*u,255*(v+u)/2);
                case 3:return rgb(255*v,255*u,255-255*v,80+160*u);
                case 4:return rgb(215*(v+u)/2,158*u+55*v,205-110*v-85*u);
                case 5:return rgb(255*(v+u)/2,255*v,255*u);
                case 6:return rgb(234*(v+2*u)/3,193*(2*v+u)/3,221-149*u);
                case 7:return rgb(x,y,(x+y)>>1);
            }
        });
        const src=asPng(w,h,data);
        const file=await output(src,'webp',100);
        const [ref,decoded]=reference([{op:2,data,w,h,q:100},file]);
        compare(decoded.data,data,w,'visible');
        const stats=analyze(data,w,h);
        const ratio=(file.data.length/ref.data.length).toFixed(1);
        console.log(w+'x'+h,k,ratio,file.data.length,ref.data.length,stats.join(' '));
        if((w===321&&k===0)||(w===256&&k===1)){
            writeFileSync(out+w+'-'+k+'.png',src);
            writeFileSync(out+w+'-'+k+'.webp',file.data);
            writeFileSync(out+w+'-'+k+'-reference.webp',ref.data);
        }
    }
}
