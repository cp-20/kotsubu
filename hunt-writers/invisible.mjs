import { writeFileSync } from 'node:fs';
import { random } from '../test/screens.mjs';
import { rgba, asPng, output, reference, compare, folder, channels, chunks, many } from './helpers.mjs';
import { apng } from '../test/inputs.mjs';
const root=folder('invisible'),pairs=[];
for(const [w,h,kind] of [[15,16,0],[96,96,1],[256,256,2],[512,512,3],[512,512,4],[512,512,5],[256,256,1]]){
    const randomColor=random(39305+17);
    const colors=[[241,42,18],[3,33,246],[30,196,84],[245,227,27]];
    const plain=rgba(w,h,(x,y,i)=>{
        const middle=Math.abs(x-w/2)<w*.25&&Math.abs(y-h/2)<h*.25;
        const c=kind===0?colors[(((x/9)|0)+((y/9)|0))%4]:kind===2||kind===3?colors[0]:x%2===0?colors[1]:colors[3];
        const a=kind===0?Math.round(Math.max(0,Math.min(255,255*(.25*Math.min(w,h)-Math.hypot(x-w/2,y-h/2))))):
            kind===3?0:kind===4?(i===1?255:0):kind===5?(middle?255:0):+(x>=w/4&&x<3*w/4&&y>=h/4&&y<3*h/4)*255;
        return a?[...c,a]:[0,0,0,0];
    });
    const other=Buffer.from(plain);
    for(let i=0;i<other.length;i+=4)if(!other[i+3])for(let c=0;c<3;c++)other[i+c]=kind===5?((i*7+c*3)>>2)&255:randomColor(256);
    const images=[plain,other],src=images.map(p=>asPng(w,h,p)),name=kind+'-'+w;
    const cols=[];
    for(const [format,q] of [['webp',89],['webp',90],['webp',99],['webp',100],['png',90]]){
        const files=await Promise.all(src.map(s=>output(s,format,q)));
        const ref=reference(images.map(data=>({op:format==='png'?5:2,data,w,h,q})));
        const got=reference([...files,...ref]);
        for(const decoded of got)compare(decoded.data,plain,w,format==='png'||q===100?'visible':'alpha',name);
        const size=f=>f.data.length;
        const peak=got[0].data.reduce((m,v,i)=>i%4===3?m:Math.max(m,Math.abs(v-got[1].data[i])*plain[i|3]/255),0);
        const spec=files.map(f=>chunks(f.data).some(([n])=>n==='VP8L')?'L':'V').join('');
        const metric={name,format,q,spec,a:size(files[0]),b:size(files[1]),libref:size(ref[1]),peak};
        if(q===100){
            const both=reference([6,7].map(op=>({op,w,h,q:70,data:other})));
            const [decoded]=reference([both[0]]);
            compare(decoded.data,other,w,'all',name+' reference exact');
            compare(got[1].data,other,w,'all',name+' exact');
            metric.exact=both[0].data.length;
            metric.cleaned=both[1].data.length;
        }
        pairs.push(metric);
        console.log(Object.values(metric).join(' '));
        if((name==='1-96'||name==='0-15'||name==='3-512')&&format==='webp'&&[90,100].includes(q)){
            files.forEach((f,j)=>{
                writeFileSync(root+name+'-input-'+j+'.png',src[j]);
                writeFileSync(root+name+'-'+q+'-'+j+'.webp',f.data);
            });
            writeFileSync(root+name+'-'+q+'-ref.webp',ref[1].data);
        }
        if(format==='webp'&&q===90){
            for(const p of [plain,got[0].data,got[1].data,got[3].data])cols.push(rgba(w,h,(x,y,i)=>{
                const alpha=p[4*i+3]/255;
                return [...[0,1,2].map(k=>Math.round(p[4*i+k]*alpha+(1-alpha)*234)),255];
            }));
        }
    }
    if(kind<2&&w<128){
        const row=Buffer.concat(many(h,y=>Buffer.concat(cols.map(c=>c.subarray(4*w*y,4*w*(y+1))))));
        const factor=kind===0?14:3;
        await channels(4*w,h,row).resize(4*w*factor,h*factor,{kernel:'nearest'}).png().toFile(root+name+'-compare.png');
    }
}
writeFileSync(root+'data.json',JSON.stringify(pairs));
