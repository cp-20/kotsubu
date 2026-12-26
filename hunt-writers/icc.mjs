import assert from 'node:assert/strict';
import {writeFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {flat,stream,tiff} from '../test/inputs.mjs';
import {vp8x,riff,anim,anmf,flags,chunk} from '../native/test/readers/writers/webp.mjs';
import {icc} from '../native/test/readers/writers/jpeg.mjs';
import {defined} from '../native/test/readers/programs.mjs';
import {chunks,output,folder,reference,asPng} from './helpers.mjs';
const root=folder('icc'),before=process.argv.includes('before'),useLean=process.argv.includes('lean');
const sizes=[[132,0,true],[132,1,false],[132,0xffffffff,false],[143,1,false],[144,1,true],[144,2,false],[168,3,true],[168,4,false],[200,0x40000000,false]];
function profile(size,tags){
    const p=Buffer.alloc(size);
    p.writeUInt32BE(size);
    p[8]=size%4?2:4;
    p.write('mntrRGB XYZ ',12);p.write('acsp',36);
    p.set([0,0,246,214,0,1,0,0,0,0,211,45],68);
    p.writeUInt32BE(tags,128);
    return p;
}
function sources(p){
    const picture=flat.webp(1,1).subarray(12),still=flat.jpeg(1,1);
    const frame=anmf([0,0,1,1],30,2,picture);
    const jpeg=n=>Buffer.concat([still.subarray(0,2),icc(p,Array.from({length:n},(_,i)=>i+1),n),still.subarray(2)]);
    const tagged=tiff({256:1,257:1,258:8,259:1,262:2,273:8,277:3,278:1,279:3,34675:12},Buffer.concat([Buffer.from([31,44,19,0]),p]));
    const at=tagged.readUInt32LE(4)+2+9*12;
    tagged.writeUInt16LE(7,at+2);tagged.writeUInt32LE(p.length,at+4);
    return {
        webp:riff(vp8x(flags.icc,1,1),chunk('ICCP',p),picture),
        movie:riff(vp8x(flags.icc|flags.animation,1,1),chunk('ICCP',p),anim(3),frame,frame),
        jpeg:jpeg(1),parts:jpeg(3),tiff:tagged,
        png:asPng(1,1,Buffer.from([1,2,3,255]),p),
    };
}
const files=[],rows=[],cases=[],readable=[],strict=[];
let refused=0,problems=0;
for(const [size,tags,ok] of sizes){
    const profileData=profile(size,tags);
    for(const [from,data] of Object.entries(sources(profileData))){
        if(from!=='tiff'&&from!=='png')readable.push(data);
        const label=[from,size,tags].join('-');
        if(size===132&&tags===1)writeFileSync(root+label+'.source',data);
        const formats=from==='movie'?['webp','png']:['webp','png','jpeg','baseline-jpeg'];
        for(const format of formats){
            const want=ok&&(from!=='movie'||format!=='png'),tag=label+'-'+format;
            const file=await output(format==='jpeg'?stream(data,7):data,format,90);
            let found;
            if(format==='png'){
                const chunk=chunks(file.data).find(([name])=>name==='iCCP')?.[1];
                found=chunk&&inflateSync(chunk.subarray(chunk.indexOf(0)+2));
            }else if(format==='webp')found=chunks(file.data).find(([name])=>name==='ICCP')?.[1];
            else found=reference([file])[0].profile;
            const kept=!!found?.length,wrong=kept!==want;
            if(kept)assert.deepEqual(found,profileData);
            if(wrong)problems++;
            if(size===132&&tags===1){
                writeFileSync(root+tag+'.result',file.data);
                if(format==='png'&&from!=='movie')try {reference([file]);} catch(e){refused++; console.log(tag,e.message.split('\n').slice(0,2).join(' '));}
            }
            rows.push({tag,from,format,want,kept,wrong});files.push(file.data);
        }
    }
}
if(useLean){
    const sources=await defined(readable);
    assert(sources.every(s=>s.sound&&s.steps.length));
    const verdicts=await defined(files,'--strict');
    verdicts.forEach((r,i)=>{
        if(Object.keys(r).length)strict.push({...rows[i],r});
    });
    console.log('definitions read',sources.length,'sources; strict rejected',strict.length,'outputs',JSON.stringify(strict.slice(0,3)));
    assert.equal(strict.length,problems);
}
console.log('outputs',rows.length,'wrong',problems,'strict libpng refused',refused);
writeFileSync(root+'cases.json',JSON.stringify({rows,strict}));
if(before){assert(problems>0);assert(refused>0);}else assert.equal(problems,0);
