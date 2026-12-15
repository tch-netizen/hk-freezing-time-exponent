// Exploratory double-precision check. Stop on leaving the specified graph family.
// Each cell is 1--b--1. A threshold contact may join its two outer sites.
// State variables are gaps, with weighted means evaluated in the moving frame.
'use strict';
function run({m, q, d, pad, cells, head=.7, extra=.05, a=q, limit=2000000, trace=false}) {
  const outer=q/a;
  const masses=[m,a,outer], links=[0,0], allow=new Set(), events=[];
  const neck=outer===1 ? [] : [2,Math.round(.75*q),2,Math.round(1.25*q),1];
  for (let b of neck){links.push(q/b/masses.at(-1));masses.push(b);}
  function add(b,eligible) {
    if (eligible) allow.add(masses.length-1);
    masses.push(b,1);
    links.push(q/b,q/b);
  }
  for(let i=0;i<pad;i++) add(d,false);
  for(let i=0;i<cells;i++) {add(2*q,true); add(d,false);}
  for(let i=1;i<pad;i++) add(d,false);
  if(outer!==1)for(let b of [outer,...neck.slice(0,-1)].reverse()) {
    links.push(q/b/masses.at(-1)); masses.push(b);
  }
  masses.push(a,m); links.push(0,0);
  const n=masses.reduce((x,y)=>x+y), N=masses.length, last=N-2;
  const w=Float64Array.from(masses);
  const g=Float64Array.from(links,v=>v*(1+extra/m));
  g[1]=g[last-1]=1-head*outer/m;
  g[0]=g[last]=outer*g[1]/(m+a+outer-m*outer/(m+a));
  const v=new Float64Array(N), b=new Float64Array(N), c=new Float64Array(N);
  const active=new Set();
  let travel=0, first=-1, additions=0, drops=0;
  function end(t,reason,index) {
    return {m,q,d,pad,cells,head,extra,a,n,t,reason,index,first,additions,drops,
      travel,ratio:t/n**2,cubic:t/n**3,...(trace?{events}: {})};
  }
  for(let t=0;t<=limit;t++) {
    for(let i=0;i<N;i++) {
      b[i]=0; c[i]=w[i];
    }
    for(let i=0;i<=last;i++) {
      const h=g[i];
      if(h>1) return end(t,'split',i);
      if(!(h>0)) return end(t,'merge',i);
      b[i]+=w[i+1]*h; b[i+1]-=w[i]*h;
      c[i]+=w[i+1]; c[i+1]+=w[i];
      if(i===last) continue;
      const j=i+2, f=h+g[i+1];
      if(f<=1) {
        if(!allow.has(i)) return end(t,'extra',i);
        if(!active.has(i)) {
          if(first<0) first=t;
          if(trace) events.push([t,i,travel]);
          active.add(i); additions++;
        }
        b[i]+=w[j]*f; b[j]-=w[i]*f;
        c[i]+=w[j]; c[j]+=w[i];
      } else if(active.delete(i)) drops++;
    }
    for(let i=0;i<N;i++) v[i]=b[i]/c[i];
    travel+=v[0];
    for(let i=0;i<=last;i++) g[i]+=v[i+1]-v[i];
  }
  return end(limit,'limit',-1);
}
module.exports={run};
if(require.main===module) {
  for(const s of process.argv.slice(2)) console.log(JSON.stringify(run(JSON.parse(s))));
}
