import assert from 'node:assert/strict';
import { writeFileSync } from 'node:fs';
import sharp from 'sharp';
import { many, rgba, channels, output, reference, chunks, readMovie, compare, folder, asPng } from './helpers.mjs';
import { apng, apngOf } from '../test/inputs.mjs';
import { gifOf, gifScreens } from '../test/screens.mjs';
const root=folder('motion'),mode=process.argv[2]||'gif';
const palette=[[254,254,254],[8,8,8],[9,13,245],[238,220,5],[225,15,23],[13,195,66],[248,248,248],[0,0,0]];
let screens=0,files=0,areas=0,blocks=0,hidden=0,maximum=0,example,large=0;
const results=[];
const luma=(buf,i)=>.299*buf[i]+.587*buf[i+1]+.114*buf[i+2];
const under=(f,w,h)=>rgba(w,h,(x,y,i)=>{
    const a=f[4*i+3]/255,bg=((x>>3)^(y>>3))&1?196:140;
    return [...[0,1,2].map(j=>Math.round(bg*(1-a)+a*f[4*i+j])),255];
});
async function compareScreens(tag,src,w,h,want,q,resize,view){
    const file=await output(src,'webp',q,resize);
    const got=readMovie(file),k=file.w,b=file.h;
    const {pixels}=got;
    const all=chunks(file.data).filter(([n])=>n==='ANMF');
    const lossy=all.some(([,p])=>p.toString('latin1',16,20)!=='VP8L');
    assert.equal(got.times.length,want.length/(4*k*b));
    compare(pixels,want,k,lossy?'alpha':'visible',tag);
    hidden+=all.filter(([,p])=>p[15]===0&&p.toString('latin1',16,20)==='ALPH').length;
    areas+=k*b*file.frames;screens+=file.frames;files++;
    const stats={tag,lossy,q,size:file.data.length,rest:0,worst:0,n:0,mse:0,sum:0};
    const sheet=[],add=i=>sheet.push(under(i,k,b));
    for(let n=0;n<file.frames;n++){
        const ix=n*k*b*4, p=want.subarray(ix,ix+k*b*4),a=pixels.subarray(ix,ix+k*b*4);
        if(view&&[0,1,2,6,8,16,31,32,33,34].includes(n)){
            add(p);add(a);
        }
        if(!lossy||q<50)continue;
        const blank=n%35===16||n%35===17;
        for(let i=0;i<p.length;i+=4){
            if(p[i+3]!==255)continue;
            const r=a[i]-p[i],g=a[i+1]-p[i+1],b=a[i+2]-p[i+2],peak=Math.max(Math.abs(r),Math.abs(g),Math.abs(b));
            stats.mse+=r*r+g*g+b*b;stats.n++;
            if(blank){stats.worst=Math.max(stats.worst,peak);stats.rest+=peak>20;stats.sum+=peak;}
        }
        for(let y=0;y+1<b;y+=2)for(let x=0;x+3<k;x+=4){
            let sum=0,opaque=true;
            for(let j=0;j<2;j++)for(let i=0;i<4;i++){
                const at=((y+j)*k+x+i)*4;
                if(p[at+3]!==255)opaque=false;
                sum+=luma(p,at)-luma(a,at);
            }
            if(!opaque)continue;
            const error=Math.abs(sum)/8;
            if(error>maximum){maximum=error;example=[tag,q,n,x,y,got.areas[n]];}
            if(error>32)large++;
            blocks++;
        }
    }
    results.push(stats);
    if(view){
        const raw=Buffer.concat(many(sheet.length/2,i=>Buffer.concat(many(b,y=>
            Buffer.concat(sheet.slice(i*2,i*2+2).map(p=>p.subarray(4*k*y,4*k*(y+1))))))));
        await channels(2*k,b*sheet.length/2,raw).png().toFile(root+tag+'.png');
        writeFileSync(root+tag+'.webp',file.data);
    }
}
function movie(w,h,n,kind){
    const y=kind&1,alpha=kind&2,style=kind&4;
    const d=Math.max(1,Math.min(16,(Math.min(w,h)-1)>>2));
    return many(n,j=>{
        const phase=j%35,at=phase===8||phase===7?6:phase;
        const p=at%6,q=at%7;
        const a=1+Math.floor(p*(w-d-1)/5),b=1+Math.floor(q*(h-d-1)/6);
        const indices=Uint8Array.from({length:w*h},(_,i)=>{
            const x=i%w,o=Math.floor(i/w);
            if(phase===0||phase===16||phase===17)return alpha?7:0;
            if((x>=a&&x<a+d&&o>=b&&o<b+d)||(x>=w-a-d&&x<w-a&&o>=h-b-d&&o<h-b))
                return style?1+at%5:1;
            if(y&&(x===(at*13)%w||o===(at*13)%h))return 2;
            if(alpha&&(x<w/2||o>h/2))return 7;
            return 0;
        });
        return {x:0,y:0,w,h,indices,none:alpha?7:undefined,gone:alpha?2:1,delay:j%4,interlaced:!!(j%2)};
    });
}
if(mode==='gif'||mode==='apng'){
    for(const [w,h,n] of [[17,17,35],[63,67,36],[93,65,100],[128,129,37],[257,127,38],[257,129,35],[511,73,36]]){
        for(let kind=0;kind<8;kind++){
            const frames=movie(w,h,n,kind),shown=gifScreens(w,h,palette,frames),s=mode==='gif'?gifOf(w,h,palette,frames):apng(w,h,shown,frames.map(f=>[f.delay,100]),1);
            const full=Buffer.concat(shown);
            for(const width of [w,Math.floor(w*.73),Math.max(3,w>>2)]){
                const resize={width},exact=width===w?full:readMovie(await output(s,'png',90,resize)).pixels;
                for(const q of width===w?[1,55,89,90,100]:[89,100]){
                    const name=[mode,w,h,kind,width,q].join('-');
                    await compareScreens(name,s,w,h,exact,q,resize,w===257&&h===127&&q===89&&width===w&&(kind===7||kind===4));
                }
            }
        }
        console.log(w,h,{files,screens,areas,blocks,hidden,maximum,example,large});
    }
}
if(mode==='limit'){
    for(const [w,h,n] of [[128,128,1000],[256,64,1000],[512,512,64],[1024,1024,16],[2048,1024,8],[8192,256,8]]){
        const inputs=[],screens=[];
        let last=Buffer.alloc(4*w*h);
        for(let i=0;i<n;i++){
            const rx=i%13===3||!i?w:1,ry=i%13===3||!i?h:1;
            const x=(i*17)%(w-rx+1),y=(i*13)%(h-ry+1);
            const color=[...(i%3===1?palette[1]:palette[6]),i%4===0?0:i%4===2?128:255];
            const source=Buffer.alloc(4*rx,Buffer.from(color));
            const rows=Buffer.alloc(ry*(1+rx*4),Buffer.concat([Buffer.alloc(1),source]));
            for(let b=0;b<ry;b++)source.copy(last,4*((y+b)*w+x));
            screens.push(Buffer.from(last));
            inputs.push({x,y,w:rx,h:ry,rows,delay:i%2?65535:1,unit:i%2?1:65535,gone:0,blend:0});
        }
        const src=apngOf(w,h,{frames:inputs,plays:65535}),want=Buffer.concat(screens);
        for(const q of [1,89,100])await compareScreens('limit-'+w,src,w,h,want,q,{},false);
        const png=await output(src,'png',90);
        compare(readMovie(png).pixels,want,w,'visible','limit-'+w+'x'+h);
        console.log(w,h,n,src.length,png.data.length);
    }
}
console.log(mode,{files,screens,areas,blocks,hidden,maximum,example,large});
writeFileSync(root+mode+'.json',JSON.stringify(results));
assert.equal(large,0);
