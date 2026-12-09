'use strict';
const assert=require('node:assert/strict');
const B=10_000_000;
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function mod(x,p){return ((x%p)+p)%p}
function squares(p){const t=new Uint8Array(p);for(let a=1;a<=(p-1)/2;a++)t[a*a%p]=1;return t}
function high(n,p){let P=p;while(P*p<=n)P*=p;return P}
function q3(n){let t=1;while(2*t<=n)t*=2;return 6*t<=4*n&&4*n<7*t}
const cases=[[7,2],[3,8],[23,2],[41,2],[113,2],[137,2],[233,2]].filter(([q,k])=>q3(q**k));
const expected=new Map([[49,[3,0,245773,33]],[6561,[197,4,0,null]],[1681,[61,2,0,null]],[12769,[351,3,0,null]],[54289,[1291,8,0,null]]]);
let monomialChecks=0;
for(const [q,k] of cases){
  const n=q**k, real=q%4===1, disc=real?q:-q;
  assert(prime(q));assert(!real||q%24===17);
  const rows=[];
  for(let p=3;p<n;p+=2){
    if(p===q||!prime(p)||2*high(n,p)<=n)continue;
    const t=squares(p);if(!t[mod(disc,p)])continue;
    rows.push({p,t,power:high(n,p)});
  }
  // Check the unique term of maximal denominator valuation directly.
  for(const {p,power} of rows.slice(0,25)){
    let top=0,last=0;
    for(let j=1;j<=n;j++){
      let v=1;while(j%(v*p)===0)v*=p;
      if(v===power){top++;last=j}
    }
    assert.equal(top,1);assert.equal(last,power);monomialChecks++;
  }
  const qsq=squares(q);let survivors=0,first=null;
  // Deliberately retain nonsquarefree D: an empty larger set is sufficient.
  for(let D=real?5:1;D<=B;D+=real?8:2){
    if(D%q===0)continue;
    const sign=real||D%4===3?1:-1;
    if(!real){
      const jac=(qsq[D%q]?1:-1)*(D%4===3?-1:1);
      if(jac!==-1)continue;
    }
    if(rows.every(({p,t})=>t[mod(sign*D,p)])){
      survivors++;if(first===null)first=D;
    }
  }
  const deep=rows.filter(x=>x.power!==x.p).length;
  assert.equal(JSON.stringify([rows.length,deep,survivors,first]),JSON.stringify(expected.get(n)));
  console.log({q,n,rows:rows.length,deep,B,survivors,first});
}
assert.equal(cases.length,expected.size);
assert.equal(monomialChecks,103);
console.log({monomialChecks});
