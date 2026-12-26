import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, writeFileSync } from 'node:fs';
import { crc32, inflateSync } from 'node:zlib';
import sharp from 'sharp';
import { convert } from '../dist/lite-node.mjs';
import { pngFile } from '../native/test/readers/sources.mjs';
import { chunk } from '../test/inputs.mjs';

sharp.concurrency(1);
sharp.cache(false);
export const root = 'build/hunt/';
mkdirSync(root, {recursive: true});
export const folder = name => {mkdirSync(root + name,{recursive:true}); return root + name + '/';};
export const many = (n,fn) => Array.from({length:n}, (_,i) => fn(i));
export const rgba = (w,h,fn) => {
    const buf = Buffer.alloc(w*h*4);
    for (let j=0;j<h;j++) for (let i=0;i<w;i++) buf.set(fn(i,j,j*w+i),4*(j*w+i));
    return buf;
};
export const asPng = (w,h,pixels,profile,orientation) => pngFile({w,h,frames:[{w,h,pixels}],profile,orientation});
export const channels = (w,h,p) => sharp(p,{raw:{width:w,height:h,channels:4}});
export const output = async (input,format,quality=90,bounds={}) => {
    const result = await convert(input,{format,quality,...bounds});
    return {...result, data:Buffer.from(result.data), format, q:quality, w:result.width,h:result.height};
};
const binary = Buffer.from((await sharp(await sharp({create:{width:1,height:1,channels:3,background:'#554422'}})
    .withIccProfile('srgb').png().toBuffer()).metadata()).icc);
export function profile(size=binary.length) {
    if (size===binary.length) return binary;
    const out=Buffer.alloc(size);
    binary.copy(out);
    out.writeUInt32BE(size);
    out.fill(0,84,100);
    // Make room for a private tag with a dataType and arbitrary binary bytes.
    const n=binary.readUInt32BE(128), at=132+12*n;
    out.writeUInt32BE(n+1,128);
    binary.copy(out,at+12,at);
    for(let i=0;i<n;i++)out.writeUInt32BE(binary.readUInt32BE(136+12*i)+12,136+12*i);
    out.write('zzzz',at);
    const begin=binary.length+12;
    out.writeUInt32BE(begin,at+4);
    out.writeUInt32BE(size-begin,at+8);
    out.write('data',begin);
    out.writeUInt32BE(1,begin+8);
    for(let i=begin+12,s=3137;i<size;i++)out[i]=(s=(Math.imul(s,1664525)+1013904223)>>>0)>>>24;
    return out;
}
export function reference(jobs) {
    const input = Buffer.concat(jobs.flatMap(({op=1,data,w,h,frames=1,q=90}) => [
        Buffer.from(Uint32Array.from([op,data.length,w,h,frames,q]).buffer),data]));
    const {status,stdout,stderr,error} = spawnSync(root+'reference',[],{input,maxBuffer:1<<29});
    if(status!==0) {
        const message = stderr?.toString()||'';
        const k = Number(message.match(/Request (\d+)/)?.[1] || 1)-1;
        const {data,...job} = jobs[k];
        writeFileSync(root+'bad',data);
        throw new Error(JSON.stringify({status,k,...job})+' '+message+(error??''));
    }
    let at=0;
    const next = n => stdout.subarray(at,(at+=n));
    const results=jobs.map(({w,h,frames=1})=>{
        const head=next(24),[width,height,n,len,flags,bytes]=many(6,i=>head.readUInt32LE(i*4));
        assert.deepEqual([width,height,n],[w,h,frames]);
        return {w,h,frames,flags,profile:next(bytes),data:next(len)};
    });
    assert.equal(at,stdout.length);
    return results;
}
export function compare(actual,want,w,mode,label='') {
    assert.equal(actual.length,want.length,label);
    if(actual.equals(want))return;
    for(let i=0;i<want.length;i+=4){
        if(mode==='alpha' ? actual[i+3]===want[i+3] :
            mode==='visible'&&actual[i+3]===0&&want[i+3]===0||actual.readUInt32LE(i)===want.readUInt32LE(i))continue;
        const xy=[(i/4)%w,Math.floor(i/4/w)];
        throw Error(label+' '+mode+' at '+xy+' got '+actual.subarray(i,i+4).toString('hex')+' expected '+want.subarray(i,i+4).toString('hex'));
    }
}
export function chunks(data) {
    const webp=data[0]===82, parts=[];
    let at=webp?12:8;
    if(webp){
        assert.equal(data.length%2,0);
        assert.equal(data.readUInt32LE(4)+8,data.length);
    }
    for(;at<data.length;){
        const len=webp?data.readUInt32LE(at+4):data.readUInt32BE(at);
        const name=data.toString('latin1',at+(webp?0:4),at+(webp?4:8));
        const payload=data.subarray(at+8,at+8+len);
        assert.equal(payload.length,len,name);
        if(!webp)assert.equal(crc32(data.subarray(at+4,at+8+len)),data.readUInt32BE(at+8+len),name);
        else if(len&1)assert.equal(data[at+8+len],0);
        parts.push([name,payload]);
        at+=len+(webp?8+(len&1):12);
    }
    assert.equal(at,data.length);
    return parts;
}
export function readMovie({format,w,h,frames,data}) {
    const webp=format==='webp',times=[],areas=[],images=[],parts=chunks(data);
    let loops,seq=0,head,flags;
    for(const [name,p] of parts){
        if(name==='VP8X') flags=p.readUInt32LE();
        if(name==='ANIM') loops=p.readUInt16LE(4);
        if(name==='ANMF'){
            const [x,y,a,b,t]=many(5,i=>p.readUIntLE(3*i,3));
            const rect=[2*x,2*y,a+1,b+1,p[15]];
            assert(2*x+a<w && 2*y+b<h && !(p[15]&~2));
            areas.push(rect);
            times.push(t);
        }
        if(name==='IHDR')head=p;
        if(name==='acTL'){
            assert.equal(p.readUInt32BE(),frames);
            loops=p.readUInt32BE(4);
        }
        if(name==='fcTL'){
            assert.equal(p.readUInt32BE(),seq++);
            const [a,b,x,y]=many(4,i=>p.readUInt32BE(4+i*4));
            assert(x+a<=w && y+b<=h && a && b);
            assert.equal(p.readUInt16BE(24),0);
            if(!times.length)assert.deepEqual([a,b],[w,h]);
            areas.push([x,y,a,b]);
            times.push(p.readUInt16BE(20)*1000/(p.readUInt16BE(22)||100));
            images.push([]);
        }
        if(name==='IDAT'||name==='fdAT'){
            if(name==='fdAT')assert.equal(p.readUInt32BE(),seq++);
            images.at(-1).push(name==='fdAT'?p.subarray(4):p);
        }
    }
    assert.equal(times.length,frames);
    if(webp)return {times,loops,areas,flags,pixels:reference([{data,w,h,frames}])[0].data};
    const jobs=areas.map(([x,y,w,h],i)=>{
        const frame=Buffer.from(head);
        frame.writeUInt32BE(w);frame.writeUInt32BE(h,4);
        const pieces=Buffer.concat(images[i]);
        const {engine,buffer}=inflateSync(pieces,{info:true});
        assert.equal(engine.bytesWritten,pieces.length);
        assert.equal(buffer.length,h*(4*w+1));
        return {w,h,data:Buffer.concat([data.subarray(0,8),chunk('IHDR',frame),chunk('IDAT',pieces),chunk('IEND')])};
    });
    const decoded=reference(jobs), canvas=Buffer.alloc(4*w*h);
    const pixels=Buffer.concat(areas.map(([x,y,a,b],i)=>{
        for(let v=0;v<b;v++)decoded[i].data.copy(canvas,4*((v+y)*w+x),4*v*a,4*(v+1)*a);
        return Buffer.from(canvas);
    }));
    return {times,loops,areas,pixels};
}
export function pngTime(ms) {
    const unit=[1,10,100,1000].find(u=>ms<=65535*u);
    return Math.round(ms/unit)*unit;
}
export function delays(pairs) {
    let total=0n;
    const now=()=>Number((total+8388608n)>>24n);
    return pairs.map(([num,den])=>{
        const last=now(),divisor=BigInt(den||100);
        total+=((BigInt(num*1000)<<24n)+divisor/2n)/divisor;
        return Math.min(0xffffff,now()-last);
    });
}
export const invoke = (cmd,args,input) => {
    const {status,stdout,stderr,error}=spawnSync(cmd,args,{input,maxBuffer:1<<29});
    if(status!==0)throw Error(cmd+' '+args.join(' ')+' '+stderr?.toString()+' '+error);
    return stdout;
};
export const ffmpeg = (data,kind) => invoke('ffmpeg',['-v','error','-xerror','-threads','1','-filter_threads','1',
    '-f',kind,'-i','pipe:0','-fps_mode','passthrough','-pix_fmt','rgba','-threads','1','-f','rawvideo','pipe:1'],data);
