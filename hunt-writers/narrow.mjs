import { writeFileSync } from 'node:fs';
import { many, rgba, asPng, channels, folder, output, reference } from './helpers.mjs';
const root=folder('narrow'), cases=[];
function measure(frame,w,h){
    const line=many(h,y=>many(w,x=>{
        const at=(y*w+x)*4;
        return frame[at]-frame[at+2];
    }).reduce((s,v)=>s+v,0)/w);
    const k=line.findIndex(v=>v>=0);
    const cross=k-.5-line[k-1]/(line[k]-line[k-1]);
    const a=line.slice(0,4).reduce((s,v)=>s+v,0)/4,b=line.slice(-4).reduce((s,v)=>s+v,0)/4;
    const mass=line.reduce((s,v)=>s+(b-v)/(b-a),0);
    return {cross,mass,sample:line.slice(k-3,k+3)};
}
const colors=[[18,32,236,255],[236,32,18,255]];
async function one(tag,w,h,src,bb,q) {
    const base=await output(src,'png',q,bb);
    const [want]=reference([base]);
    const [lib]=reference([{...want,q,op:3}]);
    const via=await output(base.data,'baseline-jpeg',q);
    const direct=await output(src,'baseline-jpeg',q,bb);
    const files=[direct,via,{...lib,q}];
    const frames=[want,...reference(files)].map(f=>f.data);
    const m=frames.map(p=>measure(p,base.w,base.h));
    const row={tag,w,h,width:base.w,height:base.h,q,cross:m.map(t=>+t.cross.toFixed(4)),mass:m.map(t=>+t.mass.toFixed(4)),samples:m.map(t=>t.sample)};
    cases.push(row);
    if(q===89&&(tag==='rotated'&&h===17||tag==='plain'&&h===65&&(w===1||w===5))){
        console.log(JSON.stringify(row));
        const strips=frames.map(f=>rgba(18,16,(x,y)=>f.subarray((x+20)*4*base.w,(x+20)*4*base.w+4)));
        await channels(18,64,Buffer.concat(strips)).resize(18*24,64*4,{kernel:'nearest',fit:'fill'}).png().toFile(root+[tag,w,h,q].join('-')+'.png');
    }
}
for(const q of [50,85,89,90,100]){
   for(let w=1;w<=12;w++)for(let h=63;h<=69;h++){
       const pixels=rgba(w,h,(x,y)=>colors[+(y>=29)]);
       await one('plain',w,h,asPng(w,h,pixels),{},q);
   }
   for(const h of [17,129,253,385,505,513,641,769]){
       const w=8192,edge=Math.floor(w*.447);
       const pixels=rgba(w,h,x=>colors[+(x>=edge)]);
       const [webp]=reference([{op:2,q:95,w,h,data:pixels}]);
       const exif=Buffer.from('4d4d002a00000008000101120003000000010005000000000000','hex');
       const head=Buffer.alloc(10);
       head[0]=8;head.writeUIntLE(w-1,4,3);head.writeUIntLE(h-1,7,3);
       const {riff}=await import('../test/inputs.mjs');
       const input=riff('RIFF',Buffer.concat([Buffer.from('WEBP'),riff('VP8X',head),webp.data.subarray(12),riff('EXIF',exif)]));
       await one('rotated',w,h,input,{height:65},q);
   }
}
for(const tag of ['plain','rotated'])for(const narrow of [true,false]){
   const a=cases.filter(r=>r.tag===tag&&(r.width<=4)===narrow&&r.q===89);
   const max=(key,k,j=0)=>Math.max(...a.map(r=>Math.abs(r[key][k]-r[key][j]))).toFixed(4);
   console.log(tag,narrow,a.length,'max threshold |direct-png|, |lib-png|, |via-lib|',max('cross',1),max('cross',3),max('cross',2,3),'mass',max('mass',1),max('mass',3),max('mass',2,3));
}
writeFileSync(root+'results.json',JSON.stringify(cases));
