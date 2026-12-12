'use strict';
const assert=require('node:assert/strict');
const mod=(x,p)=>((x%p)+p)%p;
function pow(a,n,p){let z=1;while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2)}return z}
function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
function divs(n){const z=[];for(let j=1;j<=n;j++)if(n%j===0)z.push(j);return z}
function trim(a){while(a.length&&a.at(-1)===0)a.pop();return a}
function rem(a,b,p){let r=a.slice(),v=pow(b.at(-1),p-2,p);
 for(let i=r.length-b.length;i>=0;i--){const c=r[i+b.length-1]*v%p;if(c)
  for(let j=0;j<b.length;j++)r[i+j]=mod(r[i+j]-c*b[j],p)}return trim(r)}
function res(a,b,p){if(!b.length)return a.length===1?1:0;
  if(a.length===1)return pow(a[0],b.length-1,p);
  if(b.length===1)return pow(b[0],a.length-1,p);
  const s=((a.length-1)*(b.length-1)%2)?-1:1;
  if(a.length<b.length)return mod(s*res(b,a,p),p);
  const r=rem(a,b,p);if(!r.length)return 0;
  return mod(s*pow(b.at(-1),a.length-r.length,p)*res(b,r,p),p)
}
function quotient(a,b){const r=a.slice(),q=Array(a.length-b.length+1).fill(0);
 for(let i=q.length-1;i>=0;i--){q[i]=r[i+b.length-1];
  if(q[i])for(let j=0;j<b.length;j++)r[i+j]-=q[i]*b[j];}
 assert(r.every(x=>x===0));return q}
const memo=new Map();
function phi(n){if(memo.has(n))return memo.get(n);
 let a=Array(n+1).fill(0);a[0]=-1;a[n]=1;
 for(const d of divs(n))if(d!==n)a=quotient(a,phi(d));memo.set(n,a);return a;}
function H(N,p){return [0,...Array.from({length:N},(_,i)=>pow(i+1,p-2,p))]}
function firstBand(n,p){let P=p;while(P*p<=n)P*=p;return n<2*P}
function Q3(n){let P=1;while(2*P<=n)P*=2;return 3*P/2<=n&&n<7*P/4}
let probes=0;
for(const [N,r,a] of [[1,3,2],[3,5,1],[3,5,2],[3,7,2],[5,7,2],[9,11,1],[9,11,2],[15,17,1]]){
 const n=N*r**a, F=[0];
 for(let j=1;j<=n;j++){
  let b=j,e=0;while(b%r===0){b/=r;e++;}
  F.push(e===a?pow(b,r-2,r):0);
 }
 for(const d of divs(N))for(let j=0;j<=a;j++){
  const basis=phi(d).map(c=>mod(c,r)),big=phi(d*r**j).map(c=>mod(c,r));
  const m=j===0?1:(r-1)*r**(j-1);
  assert.equal(res(big,F,r),pow(res(basis,H(N,r),r),r**a*m,r));probes++;
 }
}
const cases=[];
for(const [N,S,bound] of [[1,[3,5,7,11],200000],[9,[5,7],500000],[25,[3,7,11],300000],[49,[3,5,11],300000],[225,[],4000000]]){
 const old=divs(N).filter(prime), pool=[...new Set([...S,...old])];
 let out=null;
 for(let r=Math.max(N+1,3)|1;r<=bound;r+=2){
  const n=N*r*r;if(!Q3(n)||!pool.every(p=>firstBand(n,p))||!prime(r))continue;
  const units=divs(N).map(d=>res(phi(d).map(a=>mod(a,r)),H(N,r),r));
  if(units[0]&&units.slice(1).every(x=>x&&pow(x,(r-1)/2,r)===1)){
   out={N,r,n,pool,units};break;
  }
 }
 cases.push(out);
}
assert.equal(probes,48);
assert.equal(JSON.stringify(cases.map(c=>c?.r)),JSON.stringify([157,2381,4027,2897,5413]));
console.log({probes,cases});
