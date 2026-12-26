import assert from 'node:assert/strict';
import { writeFileSync } from 'node:fs';
import { deflateSync } from 'node:zlib';
import { chunk } from '../test/inputs.mjs';
import sharp from 'sharp';
import { convert as attempt } from '../dist/engine/core.mjs';
import { codec } from '../dist/engine/node.mjs';
import raster from '../dist/wasm/raster.mjs';
import { root, many, rgba, asPng, output, profile, reference, compare, chunks, ffmpeg, folder, invoke } from './helpers.mjs';

const engine=await codec('raster',raster)();
const tool=process.argv.includes('tool'),save=folder('stills');
let jobs=[],bytes=0,total=0,pixels=0;
const kinds=new Map();
const inc=key=>kinds.set(key,(kinds.get(key)||0)+1);
function flush() {
    if(!jobs.length)return;
    const images=reference(jobs.map(({file})=>file));
    let jpg;
    for(const [k,{file,want,tag,icc}] of jobs.entries()){
        const {data,w,format,q}=file, {data:actual,flags,profile}=images[k];
        const name=tag+' '+format+' q'+q;
        assert(profile.equals(icc||Buffer.alloc(0)),name+' ICC '+profile.length+' vs '+icc?.length);
        pixels+=w*file.h;
        if(format==='webp'){
            const part=chunks(data), lossless=part.some(([n])=>n==='VP8L');
            if(q===100)assert(lossless,name);
            inc(lossless?'VP8L':'VP8');
            compare(actual,want,w,lossless?'visible':'alpha',name);
            let alpha=false;
            for(let i=3;i<want.length&&!alpha;i+=4)alpha=want[i]!==255;
            assert.equal(!!(flags&16),alpha,name);
            if(part[0][0]==='VP8X')assert.equal(part[0][1][0],(icc?32:0)|(alpha?16:0),name);
            const encoded=part.find(([n])=>n==='VP8L')?.[1];
            if(encoded)assert.equal(!!(encoded[4]&16),alpha,name);
        }else if(format==='png'){
            inc('png'+flags+'-'+data[24]);
            chunks(data);
            compare(actual,want,w,'visible',name);
        }else{
            assert.equal(flags,Number(format==='jpeg'),name);
            inc(format);
            if(format==='jpeg')jpg=actual;
            if(format==='baseline-jpeg'&&jpg)compare(actual,jpg,w,'all',name);
        }
    }
    total+=jobs.length;
    jobs=[];bytes=0;
}
function draw(w,h,kind,seed) {
    const rand=()=>(seed=Math.imul(seed,1664525)+1013904223>>>0)>>>24;
    const band=[0,1,2,7,8,9,127,128,129,191,247,248,249,254,255];
    if(w*h>1000000)band.push(255);
    return rgba(w,h,(x,y,i)=>{
        const a=band[(x+7*y)%band.length];
        switch(kind){
            case 0:return [245,188,38,255];
            case 1:return [rand(),rand(),rand(),rand()];
            case 2:return [rand(),rand(),rand(),255];
            case 3:return [x^y,x*7,y*27,a];
            case 4:return [x,y,0,x===w-1&&y===h-1?1:255];
            case 5:return [x*125,y*37,i*17,0];
            case 6:return [i,i,i,255];
            case 7:return [i>>3,i>>3,i>>3,a];
            case 8:return [0,160,255,(x+y)%3===0?255:0];
            case 9:return [i%2*255,0,i%7*26,255];
            case 10:return [(x*7+y*11)>>1,(y*29+x*3)>>1,(x*13+y*3)>>1,255];
            case 11:return [x*12,y*12,(x+y)*17,i%251===0?0:255];
            case 12:return [0,0,0,255];
            case 13:return [128,128,128,255];
            case 14:return [255,255,255,255];
            case 15:return [rand(),rand(),rand(),i%16===0?255:0];
            default:{
                const n=(i+(y%5))%kind;
                return [n,n>>8,n*213,n%7===2?119:255];
            }
        }
    });
}
let serial=0;
function sub(w,h,pixels,icc){
    const rows=Buffer.alloc((4*w+1)*h);
    for(let y=0;y<h;y++){
        const base=y*(4*w+1);
        rows[base]=1;
        for(let k=0;k<4*w;k++)rows[base+1+k]=pixels[4*w*y+k]-(k>=4?pixels[4*w*y+k-4]:0);
    }
    const head=Buffer.alloc(13);head.writeUInt32BE(w);head.writeUInt32BE(h,4);head[8]=8;head[9]=6;
    const parts=icc?[chunk('iCCP',Buffer.concat([Buffer.from([97,0,0]),deflateSync(icc)]))]:[];
    return Buffer.concat([Buffer.from('89504e470d0a1a0a','hex'),chunk('IHDR',head),...parts,chunk('IDAT',deflateSync(rows)),chunk('IEND')]);
}
async function check(w,h,q,kind,icc,extra=false,careful=false){
    const want=draw(w,h,kind,123456+serial++),tag=[w,h,kind,serial].join('-'),src=(w*h>1000000?sub:asPng)(w,h,want,icc);
    assert(src.length<=8388608,tag+' '+src.length);
    const formats=['jpeg','baseline-jpeg','webp','png'];
    for(const format of formats){
        if(q===100&&format==='webp'&&w*h>2400000)continue;
        const file=await output(src,format,q);
        assert.deepEqual([file.w,file.h,file.frames],[w,h,1]);
        const {data}=file;
        if(extra){
            const name=save+tag+'-q'+q+'-'+format+'.'+(format.includes('jpeg')?'jpg':format);
            writeFileSync(name,data);
            const [actual]=reference([file]);
            const decoded=await sharp(data,{failOn:'warning',ignoreIcc:true}).ensureAlpha().raw().toBuffer();
            assert.equal(decoded.length,w*h*4,tag);
            if(format==='png'||format==='webp'&&q===100)compare(decoded,want,w,'visible',name);
            if(format==='webp'&&tool){
                invoke(root+'webpinfo',['-diag','-summary',name]);
                invoke(root+'webpmux',['-info',name]);
            }
            if(tool&&format==='png')invoke('pngcheck',['-q',name]);
            if(tool&&format.includes('jpeg'))invoke('djpeg',['-strict','-outfile','/dev/null',name]);
            const raw=ffmpeg(data,format==='png'?'png_pipe':format==='webp'?'webp_pipe':'mjpeg');
            assert.equal(raw.length,actual.data.length,name);
            if(format==='png'||format==='webp'&&q===100)compare(raw,want,w,'visible',name);
        }
        jobs.push({file,want,tag,icc}); bytes+=w*h*4+data.length;
        if(careful){
            const r=attempt(engine,src,'',{format,quality:q,width:0,height:0,careful:1});
            assert(!r.status,tag+' '+format+' careful '+r.status);
            if(format!=='webp')assert(data.equals(r.data),tag+' '+format+' careful differs');
            else {
                jobs.push({file:{...file,data:Buffer.from(r.data)},want,tag:tag+'-retry',icc});
                bytes+=w*h*4+r.data.length;
            }
        }
    }
    if(jobs.length>=128||bytes>48*1024*1024)flush();
}
const begin=process.argv[2]??'smoke';
if(begin==='smoke'){
    for(let i=0;i<16;i++)await check(i+1,17-i,[1,89,90,99,100][i%5],i,i%4===1?profile():undefined,true,true);
}
if(begin==='every'){
    for(let q=1;q<=100;q++){
        for(const [w,h] of [[1,1],[1,17],[19,1],[16,16],[17,15],[101,101]])await check(w,h,q,(q+w+3*h)%16,undefined,false,q%10===0);
        for(const kind of [1,2,6,8,12,13,14])await check(1,1,q,kind);
    }
    for(let w=1;w<=33;w++)for(let h=1;h<=33;h++)await check(w,h,1+((w*17+h*31)%100),(w+5*h)%16);
}
if(begin==='profile'){
    for(const size of [undefined,65516,65520,131036,131040,196556,196560,262144]){
        const color=profile(size);
        for(const [w,h,k] of [[1,1,0],[257,77,6],[33,256,2],[272,65,7],[193,73,3]]){
            for(const q of [1,80,90,99,100])await check(w,h,q,k,color,size===262144&&k===3,true);
        }
    }
}
if(begin==='blocks'){
    for(const w of [1,2,3,7,8,9,15,16,17,31,32,33,63,64,65,255,256,257,511,512,513,1023,1024,1025,2047,2048,2049,4095,4096,4097,8189,8190,8191,8192]){
        const h=Math.min(299,Math.max(1,Math.floor(65536/w)));
        for(const [a,b] of [[w,h],[h,w]])for(const [kind,q] of [[0,1],[1,89],[3,90],[2,97],[15,99],[6,100],[257,100]])
            await check(a,b,q,kind,undefined,false,w>=8191);
    }
    for(const n of [2,3,4,5,7,8,15,16,17,31,32,33,63,64,65,127,128,129,254,255,256,257,258,511,512]) {
        for(const w of [33,65,255,256,257])await check(w,Math.ceil(4097/w),100,n);
    }
}
if(begin==='large'){
    for(const [w,h] of [[8192,1],[1,8192],[8192,3],[3,8192],[8192,732],[732,8192],[3000,2000],[2400,1000],[4096,512]]){
        for(const [q,k] of [[1,10],[89,3],[90,10],[96,0],[99,4],[100,3]]){
            await check(w,h,q,k,q===90?profile(262144):undefined,w*h<30000&&q===100,w*h<=2400000&&q===100);
            flush();
        }
        console.log(w,h,total);
    }
}
flush();
console.log(begin,total,'files',pixels,'pixels',Object.fromEntries(kinds));
