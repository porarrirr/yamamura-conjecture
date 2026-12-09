"use strict";
function ok(x){if(!x)throw Error("control failed");}
function prime(n){for(let d=2;d*d<=n;++d)if(n%d===0)return false;return n>1;}
function pm(a,n,p){a=(a%p+p)%p;let r=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)r=r*a%p;return r;}
function ch(a,p){const c=pm(a,(p-1)/2,p);return c===p-1?-1:c;}
function mod(a,p){return (a%p+p)%p;}
let cubic=0, collisions=0, shift=0, even=0, band=0, multiplier=0;
for(let q=7;q<=137;++q)if(prime(q)){
 for(let a=1;a<q;++a){
  const base=Array(q).fill(0);
  for(let x=0;x<q;++x)++base[(x*x*x+a*x)%q];
  const off=base.reduce((v,n)=>v+n*(n-1),0);
  const diag=Array.from({length:q},(_,x)=>x).filter(x=>(3*x*x+a)%q===0).length;
  ok(off+diag===q-ch(-3,q));
  ok(base.filter(n=>n===2).length<=2);
  for(let b=0;b<q;++b){const sz=Array.from({length:q},(_,x)=>base[mod(x-b,q)]).filter(n=>n>0).length;
   ok(2*(q-3)<=3*sz&&3*sz<=2*(q+3));++cubic;}
  ++collisions;
 }
 for(let d of [2,3])for(let a of [1,2,q-1])for(let b=1;b<q;++b){
  const set=new Set(Array.from({length:q},(_,x)=>mod(a*pm(x,d,q)+b,q)));
  const both=[...set].filter(x=>set.has(mod(-x,q))).length;
  const g=d===2?2:(q%3===1?3:1);
  if(g===1)ok(set.size===q);
  else {
   ok(set.size===(q-1)/g+1);
   // The nonzero-to-weight expansion is independent of the direct value census.
   const powSet=new Set(Array.from({length:q-1},(_,i)=>pm(i+1,d,q))), inv=pm(a,q-2,q);
   const tst=Array.from({length:q},(_,y)=>y).filter(y=>
      (y===b||powSet.has(mod((y-b)*inv,q)))&&
      (mod(-y,q)===b||powSet.has(mod((-y-b)*inv,q)))).length;
   ok(tst===both&&2*set.size-both===new Set([...set,...[...set].map(x=>mod(-x,q))]).size);
   ok((both*g*g-q)**2<=(2*g*g)**2*q);
  }
  ++shift;
 }
}
// End-to-end Band-2 local character tables, sign symmetry and reflection transfer.
for(let [p,q] of [[107,53],[167,83],[227,113],[263,131],[347,173],[467,233],[563,281],[587,293]]){
 ok(prime(p)&&prime(q)&&(p-1)%q===0);
 let h=2;while(pm(h,q,p)!==1)++h;
 for(let w of [1,2,3,p-1]){
  for(let D of [1,2,3]){
   const F=y=>ch(3*(1+w*pm(h,pm(y,2*D,q),p)),p);
   const neg=Array.from({length:q},(_,x)=>F(x)===-1);
   for(let y=0;y<q;++y){ok(neg[y]===neg[mod(-y,q)]);++even;}
   const sum=Array.from({length:q},(_,x)=>F(x)).reduce((a,b)=>a+b,0);
   for(let j of [2,3,5]){ok(sum===Array.from({length:q},(_,x)=>F((x*j)%q)).reduce((a,b)=>a+b,0));++multiplier;}
   for(let [a,b,d,e] of [[1,0,1,3],[1,1,0,1],[0,1,2,5],[1,0,0,1],[-1,1,1,0]]){
    const vals=Array.from({length:q},(_,x)=>mod(a*x*x*x+b*x*x+d*x+e,q)), image=new Set(vals);
    const union=new Set([...image,...[...image].map(y=>mod(-y,q))]);
    const hits=vals.filter(y=>neg[y]).length, hitsUnion=[...union].filter(y=>neg[y]).length;
    ok(2*hits>=hitsUnion);
    ok(hitsUnion>=union.size+neg.filter(x=>x).length-q);
    ++band;
   }
  }
 }
}
const q=101,I=new Set(Array.from({length:q},(_,x)=>1+pm(x,4,q)).map(y=>y%q));
const signed=new Set([...I,...[...I].map(y=>mod(-y,q))]);
ok(2*signed.size<q);
console.log(JSON.stringify({cubic,collisions,shift,even,band,multiplier,quarticImage:I.size,quarticSigned:signed.size}));
