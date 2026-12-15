// Report the five exploratory runs from round 4, including all recorded events.
// Binary64 arithmetic. This is a reproducibility log, not a proof.
'use strict';
const {run}=require('./wire');
const observations=[[120,430,2490],[240,832,15540],[480,1636,107896],
                    [960,3258,799417],[1440,4880,2627521]];
for (const [m,n,t] of observations) {
  const result=run({m,q:4,d:6,a:1,pad:Math.floor(.06*m),cells:2*Math.floor(m/60),
    extra:.005,limit:5000000,trace:true});
  if (result.n!==n || result.t!==t || result.reason!=='extra' || result.index!==0) {
    throw Error('Replay diverged at end mass '+m+' '+JSON.stringify(result));
  }
  console.log(JSON.stringify(result));
}
