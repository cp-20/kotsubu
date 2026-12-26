import assert from 'node:assert/strict';
import { writeFileSync } from 'node:fs';
import { codec } from '../dist/engine/node.mjs';
import { convert as attempt } from '../dist/engine/core.mjs';
import raster from '../dist/wasm/raster.mjs';
import { many, rgba, asPng, compare, channels, folder, output, reference, readMovie } from './helpers.mjs';
import { apng } from '../test/inputs.mjs';
import { gifOf, gifScreens, random } from '../test/screens.mjs';
const engine=await codec('raster',raster)(),root=folder('resample');
const mode=process.argv[2]||'exact';
let files=0,pixels=0,topRGB=0,topAlpha=0,topRaw=0,who,flat=0;
function reorient(data,w,h,angle){
    if(angle===1)return data;
    return rgba(angle>=5?h:w,angle>=5?w:h,(u,v)=>{
        const x=angle>=5?v:u,y=angle>=5?u:v;
        const index=4*(([3,4,6,7].includes(angle)?h-1-y:y)*w+([2,3,7,8].includes(angle)?w-1-x:x));
        return data.subarray(index,index+4);
    });
}
function axis(n,r,kind){
    return many(r,i=>{
        const a=i*n,b=(i+1)*n,left=Math.floor(a/r),right=Math.ceil(b/r),weights=[];
        if(kind==='points'&&n>2*r){
            for(const at of [a*4+n,a*4+3*n]){
                const q=at/(4*r);
                if(Number.isInteger(q))weights.push([q-1,.25],[q,.25]);
                else weights.push([Math.floor(q),.5]);
            }
        }else if(kind==='sinc'){
            const center=(i+.5)*n/r-.5,reach=3*n/r;
            const sinc=x=>Math.abs(x)<1e-10?1:Math.sin(Math.PI*x)/(Math.PI*x);
            let sum=0;
            for(let j=Math.max(Math.ceil(center-reach),0);j<=Math.min(Math.floor(center+reach),n-1);j++){
                const t=(j-center)*r/n,k=sinc(t)*sinc(t/3);
                weights.push([j,k]);
                sum+=k;
            }
            let total=0,rounded=0;
            for(const pair of weights){
                total+=pair[1]/sum;
                const next=Math.round(total*16384);
                pair[1]=(next-rounded)/16384;
                rounded=next;
            }
        }else{
            for(let j=left;j<right;j++)weights.push([j,(Math.min(b,(j+1)*r)-Math.max(a,j*r))/n]);
        }
        return weights.filter(([,k])=>k);
    });
}
const clipped=x=>Math.min(Math.max(x,0),255);
function wanted(data,w,h,a,b,kind,actual,name){
    const cols=axis(w,a,kind),rows=axis(h,b,kind);
    let worst=0,alpha=0,raw=0,where;
    for(let j=0;j<b;j++)for(let i=0;i<a;i++){
        let l=0,r=0,g=0,z=0;
        for(const [y,yw] of rows[j])for(const [x,xw] of cols[i]){
            const at=(y*w+x)*4,q=xw*yw*data[at+3];
            l+=q;r+=q*data[at];g+=q*data[at+1];z+=q*data[at+2];
        }
        const at=(j*a+i)*4,v=actual[at+3],cl=clipped(l);
        alpha=Math.max(alpha,Math.abs(v-cl));
        const rgb=[r,g,z].map(t=>l>0?clipped(t/l):0);
        for(let k=0;k<3;k++){
            const diff=Math.abs(actual[at+k]*v/255-rgb[k]*cl/255);
            if(diff>worst){
                worst=diff;
                where=[i,j,Array.from(actual.subarray(at,at+4)),rgb.concat(cl).map(x=>+x.toFixed(3))];
            }
            if(v>0)raw=Math.max(raw,Math.abs(actual[at+k]-rgb[k]));
        }
    }
    if(worst>topRGB)who=[name,where];
    topRGB=Math.max(topRGB,worst);topAlpha=Math.max(topAlpha,alpha);topRaw=Math.max(topRaw,raw);
    if(worst>3||alpha>2)console.log('deviation',name,where,worst,alpha);
    pixels+=a*b;
}
function convert(src,options,raw){
    const result=attempt(engine,src,'',{format:'rgba',quality:100,width:0,height:0,...options},0,raw);
    assert(!result.status,JSON.stringify([options,raw,result.status]));files++;
    return {w:result.width,h:result.height,data:Buffer.from(result.data)};
}
function source(w,h,kind){
    const some=random(w*864197+h);
    return rgba(w,h,(x,y,i)=>{
        switch(kind){
            case 0: return [some(256),some(256),some(256),255];
            case 1: return [some(256),some(256),some(256),some(256)];
            case 2: return [31,88,223,1+(x+y)%3];
            case 3: return [255,89,0,(i&1)*255];
            case 4: return [255,0,0,x===0||x===w-1||y===0||y===h-1?255:0];
            case 5: return [x%2?0:255,y%2?0:255,(x+y)%2?0:255,255];
            case 6: return [x*30,y*30,i*30,x===w-1&&y===h-1?0:255];
            case 7: return [y>h/2?0:255,x>w/2?0:255,127,127];
            case 8: return [x%4?255:0,x%4?0:255,0,x%4?0:255];
            case 9: return [y%4?255:0,0,y%4?0:255,y%4?0:255];
            default:return [55,129,200,kind-10];
        }
    });
}
if(mode==='exact'||mode==='flat'||mode==='sinc'){
    const samples=[[1,1,1],[1,19,1],[31,1,1],[33,61,20],[4,4,2],[8,10,4],[32,34,16],[111,55,55],[129,128,2],[127,128,2],
        [257,256,3],[257,257,2],[257,257,4],[254,254,4],[254,254,2],[255,254,7],[255,256,14],[31,1023,1],[45,509,1],[509,45,9],
        [1029,1,1],[511,2,1],[1,511,1],[1,8192,1],[8192,1,1],[2,8191,1],[8191,2,1],[5,8189,3],[8189,5,17],[1,8192,1],
        [512,131,8],[51,51,50],[32,821,2],[245,511,4],[256,256,4],[256,256,3],[255,255,4],[655,653,16]];
    for(const [w,h,width] of samples){
        const kinds=mode==='flat'?[1,2,3,4,5,6,7,31,63,85,127,128,166,191,220,253,254,255].map(k=>k+10):mode==='sinc'?[0,1,6]:many(10,i=>i);
        for(const k of kinds){
            const src=source(w,h,k);
            for(const kernel of mode==='sinc'?[0]:[1,2]){
                let {data,w:a,h:b}=convert(src,{width},{width:w,height:h,kernel});
                assert.equal(a,width);
                assert.equal(b,Math.max(1,Math.floor(h*width/w)));
                const kind=kernel===0?w*h<=32?'area':'sinc':kernel===2||h>64*b?'points':'area';
                const name=[w,h,a,b,k,kind].join('-');
                if(kind==='sinc'&&w>=4*a&&h>=4*b)continue;
                if(mode==='sinc'&&w===1&&h>1000)continue;
                wanted(src,w,h,a,b,kind,data,name);
                if(mode==='flat'){
                    const alpha=k-10;
                    for(let i=0;i<data.length;i+=4){
                        assert.equal(data[i+3],alpha,name);
                        if(alpha===255)assert.equal(data.readUInt32LE(i),src.readUInt32LE(),name);
                        if(data.readUInt32LE(i)!==data.readUInt32LE())flat++;
                    }
                }
            }
        }
    }
}
if(mode==='orient'){
    for(const [w,h] of [[1,200],[200,1],[2,2],[15,16],[20,21],[65,33],[129,131],[512,128],[513,127],[1,8192],[8192,1],[73,73]]){
        for(const k of [0,1,3,5,8,14]){
            const src=source(w,h,k);
            for(const width of new Set([1,Math.max(1,w>>2),Math.max(1,w>>1),Math.max(1,w-1),w])){
                const {w:a,h:b,data}=convert(asPng(w,h,src),{width});
                for(let angle=2;angle<=8;angle++){
                    const opt=angle>=5?{height:width}:{width};
                    const file=asPng(w,h,src,undefined,angle);
                    const p=convert(file,opt),label=[w,h,k,angle,width].join('-');
                    const expected=reorient(data,a,b,angle);
                    assert.deepEqual([p.w,p.h],angle>=5?[b,a]:[a,b],label);
                    compare(p.data,expected,p.w,'visible',label);
                    pixels+=a*b;
                }
            }
        }
    }
}
if(mode==='grid'){
    const w=384,h=224,a=48,b=28,n=5;
    const colors=[[255,255,255],[5,9,17],[20,79,206],[255,90,17]];
    const frames=many(n,j=>({x:0,y:0,w,h,gone:1,delay:7,indices:many(w*h,i=>{
        const x=i%w,y=(i/w)|0;
        return j===0?0:j===1?+(y%8===0):j===2?+(y%8===2):j===3?+(x%8===0):((Math.floor(y/2)+Math.floor(x/2))&1)+2;
    })}));
    const want=gifScreens(w,h,colors,frames),gif=gifOf(w,h,colors,frames);
    const png=apng(w,h,want,many(n,()=>[7,100]),1);
    const overview=[];
    for(const [source,kind] of [[gif,'points'],[png,'area']]){
        const file=await output(source,'png',100,{width:a}),got=readMovie(file);
        for(let i=0;i<n;i++)wanted(want[i],w,h,a,b,kind,got.pixels.subarray(i*a*b*4,(i+1)*a*b*4),[kind,i]);
        overview.push(got.pixels);
        console.log(kind,many(n,i=>Array.from(got.pixels.subarray(i*a*b*4,i*a*b*4+4))));
        writeFileSync(root+'thin-'+kind+'.png',file.data);
    }
    const raw=Buffer.concat(many(b*n,y=>Buffer.concat(overview.map(p=>p.subarray(y*a*4,(y+1)*a*4)))));
    await channels(a*2,b*n,raw).resize(a*2*4,b*n*4,{kernel:'nearest'}).png().toFile(root+'lines.png');
}
console.log(mode,{files,pixels,topRGB,topAlpha,topRaw,flat},JSON.stringify(who));
