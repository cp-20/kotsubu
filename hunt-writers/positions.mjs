import assert from 'node:assert/strict';
import { writeFileSync } from 'node:fs';
import { many, rgba, asPng, channels, output, reference, folder } from './helpers.mjs';
import { riff } from '../test/inputs.mjs';
const root=folder('positions');
const groups={},worst=[],all=[];
let count=0;
const cross=(line,from,to)=>{
    for(let i=Math.max(1,Math.floor(from));i<Math.min(line.length,to);i++)
        if (line[i-1]<0&&line[i]>=0) return i-.5-line[i-1]/(line[i]-line[i-1]);
    return null;
};
function position(data,w,h,angle,channel){
    const n=angle>=5?h:w, len=angle>=5?w:h;
    const reversed=[2,3,7,8].includes(angle);
    const line=many(n,i=>{
        let sum=0,num=0;
        const x=reversed?n-1-i:i;
        for(let y=Math.floor(.2*len);y<Math.ceil(.8*len);y++){
            const off=(angle>=5?x*w+y:y*w+x)*4;
            const [r,g,b]=data.subarray(off,off+3);
            sum+=channel?r-b:.299*r+.587*g+.114*b-128;
            num++;
        }
        return sum/num;
    });
    return cross(line,n*.25,n*.75);
}
function tag(data,w,h,kind,angle){
    if(angle===1)return data;
    const exif=Buffer.from('4d4d002a0000000800010112000300000001000'+angle+'000000000000','hex');
    if(kind==='jpeg'){
        const at=4+data.readUInt16BE(4);
        return Buffer.concat([data.subarray(0,at),Buffer.from([255,225,0,exif.length+8]),Buffer.from('Exif\0\0'),exif,data.subarray(at)]);
    }
    const head=Buffer.alloc(10);
    head[0]=8;head.writeUIntLE(w-1,4,3);head.writeUIntLE(h-1,7,3);
    return riff('RIFF',Buffer.concat([Buffer.from('WEBP'),riff('VP8X',head),data.subarray(12),riff('EXIF',exif)]));
}
for(const w of [31,32,33,63,64,65,127,128,129,255,256,257,511,512,513,1023,1024,1025,2049,4095,4096,4097,8191,8192]){
    const h=w<260?63:17;
    const edge=Math.floor(w*.447);
    for(const channel of [0,1]){
        const pixels=rgba(w,h,x=>channel?(x<edge?[18,32,236,255]:[236,32,18,255]):x<edge?[32,32,32,255]:[224,224,224,255]);
        const samples=[{kind:'jpeg',op:3,q:89},{kind:'jpeg',op:3,q:100},{kind:'webp',op:2,q:95}];
        const inputs=reference(samples.map(s=>({...s,w,h,data:pixels})));
        const decoded=reference(inputs.map((file,i)=>({...file,q:samples[i].q})));
        for(const [i,{kind,q}] of samples.entries()){
            const original=position(decoded[i].data,w,h,1,channel);
            const source=kind+q;
            for(const angle of [1,2,5,7]){
                const input=tag(inputs[i].data,w,h,kind,angle);
                for(const width of new Set([Math.min(w,32),Math.min(w,65),Math.min(w,127),Math.min(w,257),w])){
                    const opt=angle>=5?{height:width}:{width};
                    const variants=[['png',90],['jpeg',89],['jpeg',94],['webp',89]];
                    const files=[];
                    for(const [format,quality] of variants)files.push(await output(input,format,quality,opt));
                    const raw=reference(files);
                    for(const [j,file] of files.entries()){
                        const [format,quality]=variants[j];
                        assert.equal(angle>=5?file.h:file.w,width);
                        const result=position(raw[j].data,file.w,file.h,angle,channel);
                        assert.notEqual(result,null);
                        const geometric=result-edge*width/w,offset=result-original*width/w;
                        const key=[source,format+quality,channel].join('-');
                        const r={key,w,h,angle,width,geometric,offset,original,result};
                        if(!groups[key]||Math.abs(groups[key].offset)<Math.abs(offset))groups[key]=r;
                        count++;all.push(r);
                    }
                }
            }
        }
    }
}
writeFileSync(root+'offsets.json',JSON.stringify(all));
for(const r of Object.values(groups))console.log(r.key,r.w,r.angle,r.width,r.geometric.toFixed(3),r.offset.toFixed(3));
console.log(count);
