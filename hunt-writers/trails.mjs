import { writeFileSync } from 'node:fs';
import { rgba, channels, output, reference, folder, many, chunks, readMovie } from './helpers.mjs';
import { gifOf, gifScreens } from '../test/screens.mjs';
import { apng } from '../test/inputs.mjs';
const root=folder('trails'),seen=[],size=64,w=size,h=size;
const cases=[];
function error(frame,c){
    let peak=0,where=0,n=0,worst=0,sum=0;
    for(let i=0;i<frame.length;i+=4){
        if(i/4>=w*h-16)continue;
        const d=Math.max(...[0,1,2].map(k=>Math.abs(frame[i+k]-c)));
        if(d>peak){peak=d;where=i;}
        if(d>10)n++;
        sum+=d;
    }
    return {peak,where:[where/4%w,Math.floor(where/4/w)],color:[...frame.subarray(where,where+3)],n,sum};
}
function make(x,y,a,b,base,kind){
    const two=kind>1;
    const colors=[[base,base,base],[255,0,0],[0,0,255],[0,255,0],[255,255,0],[base>128?10:245,11,210]];
    const frames=many(3,i=>({x:0,y:0,w,h,gone:1,delay:10,indices:many(w*h,j=>{
        const u=j%w,v=Math.floor(j/w);
        if(!i&&u>=x&&v>=y&&u<x+a&&v<y+b)return kind%2?2:1;
        if(!i&&two&&u<60&&u>=56&&v>=48&&v<52)return 3;
        return i===2&&j===w*h-1?5:0;
    })}));
    const shown=gifScreens(w,h,colors,frames);
    return {shown,gif:gifOf(w,h,colors,frames),png:apng(w,h,shown,many(3,()=>[1,10]),1)};
}
async function one(x,y,a,b,base,kind,q,save=false){
    const {shown,gif,png}=make(x,y,a,b,base,kind);
    const tag=[x,y,a,b,base,kind,q].join('-');
    const jobs=[...await Promise.all([gif,png].map(f=>output(f,'webp',q))),...reference([{op:8,w,h,q,frames:3,data:Buffer.concat(shown)}])];
    const results=reference(jobs);
    const errors=results.map(r=>error(r.data.subarray(w*h*4,w*h*8),base));
    const areas=jobs.map(f=>chunks(f.data).filter(([n])=>n==='ANMF').map(([,data])=>[data.readUIntLE(0,3)*2,data.readUIntLE(3,3)*2,data.readUIntLE(6,3)+1,data.readUIntLE(9,3)+1,data[15]]));
    const delta=Math.max(errors[0].peak,errors[1].peak)-errors[2].peak;
    const brief={tag,errors,areas,delta,sizes:jobs.map(f=>f.data.length)};
    if(save){
        const deck=[];
        for(let i=0;i<3;i++){
            const row=[shown[i],...results.map(r=>r.data.subarray(4*w*h*i,4*w*h*(i+1)))];
            deck.push(Buffer.concat(many(h,j=>Buffer.concat(row.map(r=>r.subarray(4*j*w,4*(j+1)*w))))));
        }
        await channels(4*w,3*h,Buffer.concat(deck)).resize(4*w*4,3*h*4,{kernel:'nearest'}).png().toFile(root+tag+'.png');
        writeFileSync(root+tag+'-in.gif',gif);writeFileSync(root+tag+'-in.png',png);
        jobs.forEach((f,j)=>writeFileSync(root+tag+'-'+['gif','png','lib'][j]+'.webp',f.data));
        console.log(JSON.stringify(brief));
    }else cases.push(brief);
}
for(const q of [60,89])for(const base of [128,254])for(const kind of [0,1,2,3])
    for(const [x,y] of [[16,16],[17,17],[16,17],[17,16]])for(const [a,b] of [[15,15],[16,16],[17,17],[30,25],[2,1],[1,2]])
        await one(x,y,a,b,base,kind,q);
const selections=[];
for(const index of [0,1,2])for(const q of [89,60])selections.push(cases.filter(c=>c.tag.endsWith('-'+q)).toSorted((a,b)=>b.errors[index].peak-a.errors[index].peak)[0]);
selections.push(cases.toSorted((a,b)=>b.delta-a.delta)[0]);
for(const c of new Set(selections))await one(...c.tag.split('-').map(Number),true);
writeFileSync(root+'quality.json',JSON.stringify(cases));
