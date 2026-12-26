import assert from 'node:assert/strict';
import { existsSync, readdirSync, writeFileSync } from 'node:fs';
import sharp from 'sharp';
import { root, many, rgba, asPng, output, reference, compare, chunks, folder, channels } from './helpers.mjs';
import { random } from '../test/screens.mjs';

const visual=folder('visual'),numbers=folder('metrics');
const mode=process.argv[2]||'chart';
const clamp=x=>Math.max(0,Math.min(255,Math.round(x)));
const colors=[[246,250,254],[14,34,73],[71,142,203],[243,72,50],[8,180,127],[243,185,33],[255,255,255]];
const letters=[
    [30,17,17,30,20,18,17],[17,17,17,17,17,17,14],[17,25,25,21,19,19,17],[31,16,16,30,16,16,31],
    [14,17,16,14,1,17,14],[4,14,21,4,4,4,4],[7,4,4,4,4,4,7],[28,4,4,4,4,4,28],
    [14,17,19,21,25,17,14],[4,12,4,4,4,4,14],[14,17,1,2,4,8,31],[14,17,1,6,1,17,14]
];
function text(x,y){
    const n=Math.floor(x/7),i=Math.floor(y/12),row=y%12,bit=x%7;
    return x>=0&&y>=0&&row<7&&bit<5&&(letters[(n*7+i*13)%letters.length][row]&(16>>bit));
}
function draw(name,w,h){
    const some=random(3458691);
    return rgba(w,h,(x,y,i)=>{
        const v=x/(w-1),u=y/(h-1),d=Math.hypot(x-w/2,y-h/2);
        const rgb=(a,b,c,r=255)=>[clamp(a),clamp(b),clamp(c),clamp(r)];
        switch(name){
            case 'solid':return [57,127,213,255];
            case 'ramp':return rgb(8+240*v,5+220*u,100+100*(v+u)/2);
            case 'mono':return rgb(255*v,255*v,255*v);
            case 'fade':return rgb(255,64,0,255*v);
            case 'cutout':{
                const a=Math.min(1,Math.max(0,0.5+Math.min(h*.44-d,d-h*.18)))*255;
                if(!a)return [0,255,255,0];
                return x<w*.48?[252,66,9,a]:[10,55,246,a];
            }
            case 'glyph':{
                const a=text(x-3,y-3);
                const c=colors[(Math.floor(y/12)%5)+1];
                return a?[...c,255]:[0,255,128,0];
            }
            case 'screen':{
                const k=y<23?1:y>=h-20?2:x<54?0:6,ink=text(x-3,y-3);
                if(y===23||x===53||y===h-20)return [191,204,220,255];
                const on=[6,1,2].includes(k)&&k!==6;
                return [...colors[ink?(on?6:1+(Math.floor(y/12)%5)):k],255];
            }
            case 'rules':{
                const bold=(y%53===0||x%47===0),fine=(x%9===1||y%13===2);
                return [...colors[bold?3:fine?1:6],255];
            }
            case 'frequency':{
                const k=128+127*Math.cos(.002*d*d+.08*d);
                return rgb(k,k,k);
            }
            case 'tiles':return [...colors[((x>>3)+(y>>3)*3)%7],255];
            case 'noise':return [some(256),some(256),some(256),255];
            case 'smooth':{
                const c=7*Math.sin(x/15)*Math.cos(y/14)+Math.sin((x+y)*.35)*3+some(4)-2;
                return rgb(100+60*v+c,50+130*u+c,230-90*u-50*v+c);
            }
            case 'shadow':{
                const m=Math.max(Math.abs(x-w/2)-w/4,Math.abs(y-h/2)-h/4,0),a=Math.exp(-m*m/150);
                if(m)return rgb(3,15,31,160*a);
                return [...colors[text(x,y)?6:1],255];
            }
            case 'edges':{
                const alpha=Math.floor((x%16)*17),col=colors[(Math.floor(x/16)+Math.floor(y/16))%7];
                return [...col,alpha];
            }
            case 'dots':return [...colors[((x^y)&1)?1:6],255];
        }
        throw Error(name);
    });
}
function composite(data,w,light){
    const out=Buffer.alloc(data.length);
    for(let i=0;i<data.length;i+=4){
        const x=i/4%w,y=Math.floor(i/4/w),background=light??(((x>>4)^(y>>4))&1?213:141),a=data[i+3];
        for(let k=0;k<3;k++)out[i+k]=Math.floor((data[i+k]*a+background*(255-a)+127)/255);
        out[i+3]=255;
    }
    return out;
}
function score(src,decoded,w,jpg){
    const p=composite(src,w,255),q=composite(decoded,w,255);
    let total=0,light=0,largest=0,weighted=0;
    for(let i=0;i<p.length;i+=4){
        const r=p[i]-q[i],g=p[i+1]-q[i+1],b=p[i+2]-q[i+2];
        total+=r*r+g*g+b*b;
        light+=(.299*r+.587*g+.114*b)**2;
        largest=Math.max(largest,Math.abs(r),Math.abs(g),Math.abs(b));
        weighted+=jpg?1:src[i+3]/255;
    }
    const psnr=(sum,n)=>+(sum?10*Math.log10(n*255**2/sum):99).toFixed(2);
    return {rgb:psnr(total,3*weighted),y:psnr(light,weighted),largest};
}
const results=[],sheets={};
async function one(name,data,w,h){
    const source=asPng(w,h,data),job={w,h,data};
    const qualities=mode==='quick'?[50,85,90,100]:[1,10,25,50,75,85,89,90,95,99,100];
    const cases=[];
    for(const [op,format] of [[2,'webp'],[4,'jpeg'],[3,'baseline-jpeg'],[5,'png']]){
        for(const q of op===5?[90]:qualities){
            const our=await output(source,format,q);
            assert.equal(our.w,w);assert.equal(our.h,h);
            cases.push({op,q,format,our});
        }
    }
    const referenceFiles=reference(cases.map(({op,q})=>({...job,op,q})));
    const decoded=reference(cases.flatMap(({our,q},i)=>[our,{...referenceFiles[i],q}]));
    for(const [i,{format,q,our,op}] of cases.entries()){
        const a=decoded[i*2].data,b=decoded[2*i+1].data,jpg=op===3||op===4;
        const ours=score(data,a,w,jpg),other=score(data,b,w,jpg);
        const k=our.data.length,r=referenceFiles[i].data.length;
        const lossless=op===5||op===2&&chunks(our.data).some(([n])=>n==='VP8L');
        compare(a,jpg?composite(data,w,255):data,w,lossless?'visible':'alpha',name);
        results.push({name,w,h,format,q,k,r,ratio:+(k/r).toFixed(2),lossless,ours,other,deltay:+(ours.y-other.y).toFixed(2),delta:+(ours.rgb-other.rgb).toFixed(2)});
        if((op===2||op===4)&&[1,50,85,90,99].includes(q)){
            const sheet=(sheets[format+q]??=[]);
            const width=220,height=110;
            const rgba=Buffer.alloc(4*width*height*3);
            for(const [index,p] of [data,a,b].entries()){
                const input=composite(p,w,jpg?255:undefined);
                const top=Math.floor((h-height)/2),left=name==='cutout'?0:Math.floor((w-width)/2);
                for(let y=0;y<height;y++){
                    const from=((y+top)*w+left)*4;
                    input.copy(rgba,(y*3+index)*4*width,from,from+4*width);
                }
            }
            sheet.push(rgba);
        }
    }
}
if(mode==='photos'){
    const dir=root+'samples/';
    for(const file of readdirSync(dir)){
        const {data,info}=await sharp(dir+file).resize(401,301,{fit:'cover'}).ensureAlpha().raw().toBuffer({resolveWithObject:true});
        await one('sample-'+file.slice(0,3),data,info.width,info.height);
    }
}else{
    for(const name of ['ramp','smooth','cutout','shadow','edges','glyph','screen','rules','frequency','tiles','dots','fade','mono','noise','solid']){
        const w=321,h=193;
        await one(name,draw(name,w,h),w,h);
    }
}
for(const [key,sheet] of Object.entries(sheets))await channels(660,sheet.length*110,Buffer.concat(sheet)).png().toFile(visual+mode+'-'+key+'.png');
writeFileSync(numbers+mode+'.json',JSON.stringify(results));
const rows=r=>r.slice(0,9).map(x=>[x.name,x.format+'-'+x.q,x.k+'/'+x.r,x.ratio,x.ours.rgb+'/'+x.other.rgb,x.ours.y+'/'+x.other.y].join(' ')).join('\n');
const list=results.filter(r=>r.r>300);
console.log(results.length,'paired outputs; largest',rows(list.toSorted((a,b)=>b.ratio-a.ratio)));
console.log('lowest RGB',rows(results.toSorted((a,b)=>a.delta-b.delta)));
console.log('lowest luma',rows(results.toSorted((a,b)=>a.deltay-b.deltay)));
for(const format of ['webp','jpeg','baseline-jpeg','png']){
    const files=results.filter(r=>r.format===format);
    console.log(format,...[1,50,85,90,99,100].flatMap(q=>{
        const group=files.filter(r=>r.q===q);
        if(!group.length)return [];
        const total=k=>group.reduce((s,r)=>s+r[k],0);
        return [q+'='+Math.round(total('k')*100/total('r'))+'%'];
    }));
}
