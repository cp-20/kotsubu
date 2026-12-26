import assert from 'node:assert/strict';
import { writeFileSync } from 'node:fs';
import { random } from '../test/screens.mjs';
import { many, rgba, asPng, output, reference, compare, folder, channels, chunks } from './helpers.mjs';
const root=folder('hidden');
let files=0,changed=0,overall=0,bound=0,highlight,largest=0,worst=[];
const switches=[],lossless=f=>chunks(f.data).some(([n])=>n==='VP8L');
const colors=[[241,42,18],[3,33,246],[30,196,84],[245,227,27]];
function sample(w,h,kind){
    const rnd=random(39305+kind),solid=colors[kind%colors.length];
    const src=rgba(w,h,(x,y,i)=>{
        const ramp=[0,1,2,15,128,254,255];
        const a=[((x%16===0||y%16===0)?255:0),((x%16===15||y%16===15)?255:0),
            (Math.abs(x/w-y/h)<1/Math.min(w,h)?255:0),((x+1)%17===0&&(y+1)%17===0?255:0),
            ((x^y)&1)*255,ramp[x%7],ramp[y%7],ramp[rnd(7)],Math.round(Math.max(0,Math.min(255,255*(.25*Math.min(w,h)-Math.hypot(x-w/2,y-h/2)))))][kind%9];
        const c=kind<9?solid:colors[(((x/9)|0)+((y/9)|0))%4];
        return a?[...c,a]:[0,0,0,0];
    });
    const other=Buffer.from(src);
    for(let i=0;i<other.length;i+=4)if(!other[i+3])for(let c=0;c<3;c++)other[i+c]=rnd(256);
    return [src,other];
}
function score(p,want){
    let sum=0,area=0,high=0,pos;
    for(let i=0;i<want.length;i+=4)if(want[i+3]){
        for(let c=0;c<3;c++){
            const e=Math.abs(want[i+c]-p[i+c])*want[i+3]/255;
            sum+=e*e;area+=want[i+3]/255;
            if(e>high){high=e;pos=i/4;}
        }
    }
    return [Math.sqrt(sum/(area||1)),high,pos];
}
function under(buf,w,h){
    return rgba(w,h,(x,y,i)=>{
        const a=buf[i*4+3]/255,bg=((x>>3)^(y>>3))&1?187:223;
        return [...[0,1,2].map(k=>Math.round(buf[4*i+k]*a+bg*(1-a))),255];
    });
}
const all=[[1,1],[1,19],[21,1],[2,2],[3,5],[8,9],[15,16],[16,17],[17,17],[31,34],[33,34],[63,65],[100,93],[128,127],[191,103],[259,257],[8192,1],[1,8192]];
const sheets=[];
for(const [w,h] of all){
    for(let k=0;k<18;k++){
        const [first,other]=sample(w,h,k);
        const one=asPng(w,h,first),two=asPng(w,h,other);
        for(const q of [1,50,85,89,90,99,100]){
            const a=await output(one,'webp',q),b=await output(two,'webp',q);
            files+=2;
            const label=[w,h,k,q].join('-');
            if(!a.data.equals(b.data)){
                changed++;
                const got=reference([a,b]);
                if(lossless(a)!==lossless(b)){
                    assert(q>=90&&q<100&&lossless(a),label);
                    const [mean,high,position]=score(got[1].data,first);
                    switches.push({label,mean,high,position,before:a.data.length,after:b.data.length});
                    compare(got[0].data,got[1].data,w,'alpha',label);
                }
                else try{compare(got[0].data,got[1].data,w,'visible',label);}
                catch(err){
                    writeFileSync(root+'input-'+label+'.png',one);writeFileSync(root+'hidden-'+label+'.png',two);throw err;
                }
            }
            if(k>=9||q>=90)continue;
            const [encoded]=reference([{op:2,data:first,w,h,q}]);
            const [raw,ref]=reference([a,encoded]).map(x=>x.data);
            compare(raw,first,w,'alpha',label);
            const [error,peak,at]=score(raw,first),[e,p]=score(ref,first);
            if(q>=85){
                worst.push({label,error,e,delta:error-e,peak,p,at});
                if(peak>largest){largest=peak;highlight=[label,error,e,at];}
            }
            if(q===85&&w===191){
                const rows=[first,raw,ref].map(p=>under(p,w,h));
                sheets.push(Buffer.concat(many(h,y=>Buffer.concat(rows.map(p=>p.subarray(y*4*w,(y+1)*4*w))))));
            }
        }
    }
}
await channels(3*191,sheets.length*103,Buffer.concat(sheets)).png().toFile(root+'compare.png');
writeFileSync(root+'hidden.json',JSON.stringify(worst));
writeFileSync(root+'choices.json',JSON.stringify(switches));
console.log('codec changes',switches.length,switches.toSorted((a,b)=>b.mean-a.mean).slice(0,3));
console.log({files,changed,largest,highlight},worst.toSorted((a,b)=>b.delta-a.delta).slice(0,4));
