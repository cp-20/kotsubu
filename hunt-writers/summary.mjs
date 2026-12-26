import {readFileSync,writeFileSync} from 'node:fs';
let records=[];
const sum=(lst,f)=>lst.reduce((s,x)=>s+f(x),0);
const max=(lst,f)=>Math.max(...lst.map(f));
for(let part=1;part<=4;part++){
    const load=name=>readFileSync('hunt-writers/records/'+part+'/'+name,'utf8');
    const a=JSON.parse(load('quality.json'));
    const results={};
    for(const [i,key] of ['gif','apng','webp'].entries()){
        const vals=a.map(({errors})=>errors[i]);
        const b={count:vals.length,fails:vals.filter(x=>x.peak>20).length,peak:max(vals,x=>x.peak),count10:sum(vals,x=>x.n),sum:sum(vals,x=>x.sum),size:sum(a,x=>x.sizes[i])};
        results['erasures-'+key]=b;
        console.log(part,'erasures',key,...Object.values(b));
        if(i===2)continue;
        const moving=JSON.parse(load(key+'.json')).filter(r=>r.lossy&&r.q>=50);
        const score={count:moving.length,n:sum(moving,r=>r.n),rest:sum(moving,r=>r.rest),worst:max(moving,r=>r.worst),drift:sum(moving,r=>r.sum),rgbError:sum(moving,r=>r.mse),size:sum(moving,r=>r.size)};
        results['motion-'+key]=score;
        console.log(part,'motion',key,...Object.values(score));
    }
    const gradients=load('gradients-all.txt').trim().split('\n').map(line=>line.split(' '));
    const g={count:gradients.length,bytes:sum(gradients,r=>+r[3]),reference:sum(gradients,r=>+r[4])};
    results.gradients=g;
    console.log(part,'gradients',...Object.values(g));
    records.push(results);
}
writeFileSync('build/hunt/regions-summary.json',JSON.stringify(records,null,2));
