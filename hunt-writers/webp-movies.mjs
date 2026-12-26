import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {many,rgba,reference,readMovie,output,compare,pngTime,chunks,folder,profile} from './helpers.mjs';
import {riff,stream} from '../test/inputs.mjs';
const root=folder('webp-movies');
const times=[0,1,2,4,5,9,10,11,65534,65535,65536,65544,65545,65546,655349,655350,655351,655449,655450,655451,6553499,6553500,6553501,6554499,6554500,6554501,0xfffffe,0xffffff];
let count=0,read=0,size=0,decodeDelta=0;
const u24=n=>Buffer.from([n,n>>8,n>>16]);
async function make(w,h,n,mode,loop,colors) {
    const parts=many(Math.min(16,n),i=>{
        const a=(mode===0||i===0)?w:Math.max(1,w-(11*i%w));
        const b=(mode===0||i===0)?h:Math.max(1,h-(13*i%h));
        const data=rgba(a,b,(x,y,j)=>[(x+y)*17+i*71,x*55+i*7,y*181+i*139,[255,255,128,0,255,204,63,1,254][(i+y*3+x)%9]]);
        return {op:2,q:i%3===1&&mode===3?79:100,data,w:a,h:b};
    });
    const files=reference(parts),decoded=reference(files);
    for(let i=0;i<parts.length;i++){
        if(parts[i].q===100)continue;
        const [asPixels]=reference([await output(files[i].data,'png')]);
        const {data}=decoded[i];
        compare(asPixels.data,data,parts[i].w,'alpha','individual VP8');
        for(let j=0;j<data.length;j++)if(data[j|3])decodeDelta=Math.max(decodeDelta,Math.abs(data[j]-asPixels.data[j]));
        decoded[i]=asPixels;
    }
    const canvas=Buffer.alloc(w*h*4),screens=[];
    const delay=many(n,i=>n>=500&&i>=times.length?0xffffff:times[(i+loop)%times.length]);
    const vp8x=riff('VP8X',Buffer.concat([Buffer.from([18+(colors?32:0),0,0,0]),u24(w-1),u24(h-1)]));
    const header=riff('ANIM',Buffer.from([127,3,255,211,loop,loop>>8]));
    const frames=many(n,i=>{
        const file=files[i%files.length],{w:a,h:b}=file;
        const x=(i*13%(w-a+1))>>1,y=(i*17%(h-b+1))>>1;
        const flags=mode>=2?i%4:2+((i>>1)&1);
        const frame=decoded[i%files.length].data;
        for(let v=0;v<b;v++)for(let u=0;u<a;u++){
            const from=(v*a+u)*4,to=((2*y+v)*w+2*x+u)*4;
            if(flags&2)frame.copy(canvas,to,from,from+4);
            else{
                const alpha=frame[from+3],near=alpha*255,far=canvas[to+3]*(255-alpha),sum=near+far;
                if(sum)for(let j=0;j<3;j++)canvas[to+j]=Math.round((near*frame[from+j]+far*canvas[to+j])/sum);
                canvas[to+3]=Math.round(sum/255);
            }
        }
        screens.push(Buffer.from(canvas));
        if(flags&1)for(let v=0;v<b;v++)canvas.fill(0,((2*y+v)*w+2*x)*4,((2*y+v)*w+2*x+a)*4);
        const payload=chunks(file.data).filter(([name])=>name!=='VP8X').map(([name,data])=>riff(name,data));
        return riff('ANMF',Buffer.concat([u24(x),u24(y),u24(a-1),u24(b-1),u24(delay[i]),Buffer.from([flags]),...payload]));
    });
    const data=riff('RIFF',Buffer.concat([Buffer.from('WEBP'),vp8x,...colors?[riff('ICCP',colors)]:[],header,...frames]));
    assert(data.length<=8388608);
    const [src]=reference([{w,h,frames:n,data}]);
    const want=Buffer.concat(screens);
    if(mode<2)compare(src.data,want,w,'visible','unblended');
    return {data,delay,want};
}
async function run(w,h,n,mode,loop,icc) {
    const {data,delay,want}=await make(w,h,n,mode,loop,icc);
    for(const q of [0,1,89,90,99,100]){
        const format=q?'webp':'png';
        const tag=[w,h,n,mode,loop,q].join('-');
        let file;
        try {
            file=await output((q===89||q===100)&&n<500?stream(data,73):data,format,q||90);
            const r=readMovie(file);
            assert.deepEqual(r.times,q?delay:delay.map(pngTime),tag);
            assert.equal(r.loops,loop,tag);
            const all=chunks(file.data);
            if(q){
                assert.deepEqual(all.find(([name])=>name==='ANIM')[1].subarray(0,4),Buffer.from([127,3,255,211]));
                if(icc)assert.deepEqual(all.find(([name])=>name==='ICCP')[1],icc);
            }else assert(!all.some(([name])=>name==='iCCP'));
            compare(r.pixels,want,w,!q||q===100?'visible':'alpha',tag);
            count++;read+=n;size+=file.data.length;
        }catch(e){
            writeFileSync(root+'source.webp',data);
            if(file)writeFileSync(root+'out.'+format,file.data);
            console.error(tag);
            throw e;
        }
    }
}
for(const [w,h,n] of [[1,1,1000],[3,2,999],[4,7,31],[17,11,32],[31,33,33],[65,65,45],[81,69,96],[129,127,39],[8192,1,28],[1,8192,28]]) {
    for(const mode of [0,1,2,3])await run(w,h,n,mode,[0,1,65534,65535][mode],mode===2?profile(n===33?262144:undefined):undefined);
    console.log(w,h,n,{count,read,size,decodeDelta});
}
