import assert from 'node:assert/strict';
import { writeFileSync } from 'node:fs';
import sharp from 'sharp';
import { apng, apngOf, stream } from '../test/inputs.mjs';
import { gifOf, gifScreens, random } from '../test/screens.mjs';
import { pngFile } from '../native/test/readers/sources.mjs';
import { convert as attempt } from '../dist/engine/core.mjs';
import { codec } from '../dist/engine/node.mjs';
import raster from '../dist/wasm/raster.mjs';
import { root, many, rgba, output, profile, reference, compare, chunks, readMovie, delays, pngTime, folder, invoke } from './helpers.mjs';

const engine=await codec('raster',raster)(), dir=folder('anim'), cli=process.argv.includes('tool');
const mode=process.argv[2]||'edges';
const odd=[[0,0],[1,65535],[1,2000],[10,60],[65535,1000],[32768,500],[65535,100],[65535,10],[65535,1],[10,0],[1,96],[1,97],[1,98],[121,12000],[1,3],[2,3],[1,7],[65534,0],[65535,0],[65535,65535],[65535,4],[65535,3],[65534,5],[50000,23],[1,60]];
const inputDelay=n=>many(n,i=>odd[i%odd.length]);
let files=0, screens=0,area=0,lossy=0,lossless=0,blends=0,partials=0,repeats=0;
function validate(file,times,loops,want,label,icc){
    let result;
    try{
        result=readMovie(file);
        const {w,h,frames,q,format,data}=file,webp=format==='webp';
        const {areas,flags,pixels}=result;
        files++;screens+=frames;area+=w*h*frames;
        assert.equal(result.loops,Math.min(loops,webp?65535:0x7fffffff),label+' loops');
        assert.deepEqual(result.times,webp?times:times.map(pngTime),label+' times');
        const list=chunks(data);
        const prof=list.find(([n])=>n===(webp?'ICCP':'iCCP'))?.[1];
        assert.equal(!!prof,!!icc&&webp,label+' profile');
        if(prof)assert(prof.equals(icc));
        const framesData=list.filter(([n])=>n==='ANMF').map(([,p])=>p.subarray(16));
        const vp8=webp&&framesData.some(p=>p.toString('ascii',0,4)!=='VP8L');
        if(q===100)assert(!vp8,label);
        if(webp){
            assert.equal(flags&~16,2+(icc?32:0),label+' flags');
            for(const [i,[x,y,a,b,f]] of areas.entries()){
                if(!f)blends++;
                if(a<w||b<h)partials++;
                if(i>0&&framesData[i].equals(framesData[i-1]))repeats++;
                if(framesData[i].toString('ascii',0,4)==='VP8L')lossless++;else lossy++;
            }
        }
        if(want)compare(pixels,want,w,vp8?'alpha':'visible',label);
        return {...result, vp8};
    }catch(e){writeFileSync(root+'wrong-'+label,file.data); throw e;}
}
async function check(tag,w,h,src,want,times,loops,qualities,opts={}){
    const {extra=false,careful=false,icc,resize={},streaming=false}=opts;
    assert(src.length<=8388608,tag);
    if(want && Array.isArray(want))want=Buffer.concat(want);
    let baseline;
    for(const q of [0,...qualities]){
        const format=q?'webp':'png', label=tag+'-'+format+'-'+q;
        const input=streaming?stream(src,137):src;
        let file;
        try {
            file=await output(input,format,q||90,resize);
            assert.equal(file.frames,times.length,label);
            if(!Object.keys(resize).length)assert.deepEqual([file.w,file.h],[w,h],label);
            const {pixels,vp8}=validate(file,times,loops,want||baseline,label,icc);
            if(!q)baseline=pixels;
            if(extra){
                const path=dir+label+'.'+format;
                writeFileSync(path,file.data);
                if(q){
                    if(cli){
                        invoke(root+'webpinfo',['-diag','-summary',path]);
                        invoke(root+'webpmux',['-info',path]);
                    }
                    const raw=await sharp(file.data,{animated:true,failOn:'warning',ignoreIcc:true})
                        .ensureAlpha().raw().toBuffer();
                    compare(raw,pixels,file.w,vp8?'alpha':'visible',label+' vips');
                }else{
                    if(cli)invoke('pngcheck',['-q',path]);
                    const raw=invoke('ffmpeg',['-v','error','-xerror','-threads','1','-filter_threads','1',
                        '-f','apng','-i',path,'-fps_mode','passthrough','-pix_fmt','rgba','-threads','1','-f','rawvideo','pipe:1']);
                    compare(raw,pixels,file.w,'visible',label+' ffmpeg');
                }
            }
            if(careful){
                const r=attempt(engine,src,'',{format,quality:q||90,width:resize.width||0,height:resize.height||0,careful:1});
                assert(!r.status,label+' careful '+r.status);
                validate({...file,data:Buffer.from(r.data)},times,loops,want||baseline,label+'-retry',icc);
            }
        }catch(err){
            writeFileSync(root+'src-'+label,src);
            if(file)writeFileSync(root+'output-'+label,file.data);
            console.error(label);
            throw err;
        }
    }
}
const wave=(w,h,k,alpha)=>rgba(w,h,(x,y,i)=>[x*37+y*61+k*11,39+x*17+k*37,y*193+x*7+k,(alpha&&i%5!==3)?i*127+k*33:255]);
const paint=(buf,w,x,y,pixel)=>buf.set(pixel,4*(y*w+x));
function marks(w,h,n,kind){
    const first=wave(w,h,0,kind&1);
    return many(n,k=>{
        if(k%16===0)return first;
        const o=Buffer.from(first);
        const j=k%9, a=(kind&2)?[0,1,127,255,255,255,255,254,255][j]:255;
        if(j===0)return o;
        const p=[255,11*j,0,a],r=[11,j*15,250,a];
        const top=Math.min(j,h-1),left=Math.min(j,w-1),bottom=Math.max(h-j,0),right=Math.max(w-j,0);
        paint(o,w,left,top,p);
        paint(o,w,right,bottom,r);
        if(j%3===1)paint(o,w,0,h-1,[0,0,0,a]);
        if(j%3===2)paint(o,w,w-1,0,[44,255,2,a]);
        if(kind&4)for(let x=0;x<w;x++)paint(o,w,x,(x+3*j)%h,[0,0,0,a]);
        return o;
    });
}
function show(n,part){console.log(part,n,{files,screens,area,lossy,lossless,blends,partials,repeats});}
if(mode==='tiny'){
    for(const [w,h,a,b] of [[4,4,1,1],[3,3,2,2],[75,33,5,3],[81,67,24,24]]){
        const colors=[[251,243,239],[2,23,40],[255,11,9],[12,53,236]];
        for(const clear of [0,1,2]){
            const n=clear===2?33:2;
            const frames=many(n,i=>({x:0,y:0,w:a,h:b,indices:many(a*b,()=>i%4),delay:i%3,gone:1,none:clear===2?0:undefined}));
            if(clear===1)frames[1].x=w-a;
            const gif=gifOf(w,h,colors,frames),want=gifScreens(w,h,colors,frames);
            const times=frames.map(f=>f.delay*10);
            const name='tiny-'+w+'-'+clear;
            await check(name,w,h,gif,want,times,1,[5,90,100],{careful:true,extra:true});
            const png=apng(w,h,want,times.map(t=>[t,1000]),1);
            await check(name+'-png',w,h,png,want,times,1,[5,90,100],{careful:true,extra:true});
        }
    }
}
if(mode==='edges'||mode==='time'){
    for(const [w,h,n] of [[1,1,1000],[2,1,35],[1,3,99],[5,7,64],[16,17,26],[71,33,33],[65,65,35],[129,127,32],[256,127,8],[256,128,8],[257,128,8],[1,8192,13],[8192,1,13]]){
        if(mode==='time'&&w*h>500)continue;
        const loops=[0,1,10,65534,65535,65536,0x7fffffff][(w+h+n)%7];
        const frames=marks(w,h,n,(n^w)%8),pairs=inputDelay(n);
        if(n===1000)for(let i=200;i<965;i++)pairs[i]=[65535,1];
        const src=apng(w,h,frames,pairs,loops);
        await check('edges-'+w+'x'+h,w,h,src,frames,delays(pairs),loops,[1,89,90,99,100],
            {careful:true,extra:w===16||w===65||w===2,streaming:w===71});
        show(n,'edge-'+w);
    }
}
if(mode==='cache'){
    for(const n of [31,32,33,63,64,65,99]){
        const w=65+(n%3),h=45+(n%7),pairs=many(n,i=>[1,i%2?120:60]);
        for(let k=0;k<8;k++){
            const frames=marks(w,h,n,k),src=apng(w,h,frames,pairs,2);
            await check('marks-'+n+'-'+k,w,h,src,frames,delays(pairs),2,[20,89,99,100],{careful:k===3});
        }
        show(n,'marks');
    }
}
if(mode==='profile'){
    for(const side of [1,17,65,101]){
        const w=side,h=w+2,n=11;
        const pairs=inputDelay(n),f=marks(w,h,n,3),frames=f.map((pixels,i)=>({pixels,w,h,x:0,y:0,delay:pairs[i][0],unit:pairs[i][1],gone:0,blend:0}));
        for(const size of [undefined,65520,262144]){
            const icc=profile(size);
            const src=pngFile({w,h,frames,profile:icc,plays:2});
            await check('profile-'+w+'-'+size,w,h,src,f,delays(pairs),2,[1,90,100],{icc,careful:true,extra:w===17});
        }
    }
}
if(mode==='gif'||mode==='scaled'){
    for(let seed=0;seed<+(process.argv[3]||48);seed++){
        const some=random(seed+8784523),n=3+some(52);
        const w=1+some(164),h=1+some(164);
        const color=()=>many([2,3,63,64,65,128,256][some(7)],()=>many(3,()=>some(256)));
        const colors=color();
        const frames=many(n,k=>{
            const palette=some(4)?colors:color();
            const full=some(4)===0||k===0&&seed%3===0;
            const a=full?w:1+some(w),b=full?h:1+some(h);
            const x=some(w-a+1),y=some(h-b+1);
            const none=some(3)?some(palette.length):undefined;
            const indices=many(a*b,i=>none!==undefined&&some(8)&&k%3===0?none:(k%4?some(palette.length):Math.floor(i/18)%palette.length));
            return {x,y,w:a,h:b,colors:palette===colors?undefined:palette,indices,interlaced:!!some(2),gone:1+some(3),none,delay:[0,1,65535,some(65536)][some(4)]};
        });
        const src=gifOf(w,h,colors,frames),want=gifScreens(w,h,colors,frames);
        const resize=mode==='gif'?{}:{width:Math.max(1,Math.floor(w/(1.1+some(12))))};
        await check('gif-'+seed,w,h,src,mode==='gif'?want:null,frames.map(f=>f.delay*10),1,[1,89,90,99,100],
            {resize,extra:seed===3||seed===19,careful:seed%7===0,streaming:seed%3===1});
        if(seed%20===0)show(seed,mode);
    }
}
if(mode==='partial'){
    const rows=(w,h,buf)=>Buffer.concat(many(h,i=>Buffer.concat([Buffer.alloc(1),buf.subarray(4*i*w,4*(i+1)*w)])));
    for(const [w,h,n] of [[3,3,35],[99,66,37],[64,65,17],[126,129,70],[217,265,7],[8192,7,15],[9,8192,19]]){
        const some=random(w*h),pairs=inputDelay(n);
        const screen=Buffer.alloc(w*h*4),want=[];
        const frames=many(n,k=>{
            const [delay,unit]=pairs[k];
            const a=k%3===0?1:1+some(w),b=k%3===0?1:1+some(h);
            const x=k===0?1:some(w+1-a),y=k===0?1:some(h+1-b);
            const pixels=wave(a,b,k,k%3===1),gone=k%7===1?2:k%5===2?1:0,blend=k%2;
            if(blend)for(let i=3;i<pixels.length;i+=4)pixels[i]=pixels[i]&1?255:0;
            const before=Buffer.from(screen);
            for(let j=0;j<b;j++)for(let i=0;i<a;i++){
                const index=4*(j*a+i),to=4*((y+j)*w+x+i);
                if(!blend||pixels[index+3])screen.writeUInt32LE(pixels.readUInt32LE(index),to);
            }
            want.push(Buffer.from(screen));
            if(gone===2)before.copy(screen);
            if(gone===1)for(let v=0;v<b;v++)screen.fill(0,4*((y+v)*w+x),4*((y+v)*w+x+a));
            return {w:a,h:b,x,y,rows:rows(a,b,pixels),delay,unit,gone,blend};
        });
        const src=apngOf(w,h,{frames,poster:rows(w,h,wave(w,h,0,0)),size:w<100?19:4096,plays:65536});
        await check('partial-'+w,w,h,src,want,delays(pairs),65536,[1,89,90,100],{careful:true,extra:w<200});
    }
}
show(0,mode+' done');
