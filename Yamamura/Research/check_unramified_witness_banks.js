'use strict';
const assert=require('node:assert/strict');

const mod=(x,p)=>((x%p)+p)%p;
function pow(a,n,p){let z=1;while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2)}return z}
function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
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
function mul(a,b,p){if(!a.length||!b.length)return [];const r=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=(r[i+j]+a[i]*b[j])%p;
 return trim(r)}
function add(a,b,p){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>((a[i]||0)+(b[i]||0))%p));}
function polyPair(n,k,p){
 n=BigInt(n);
 let a=[1],A=[],b=rem([0,1],k,p),B=[1];
 while(n){
  if(n%2n){A=add(A,rem(mul(a,B,p),k,p),p);a=rem(mul(a,b,p),k,p);}
  B=add(B,rem(mul(b,B,p),k,p),p);b=rem(mul(b,b,p),k,p);n/=2n;
 }
 return [a,A];
}
function row(n,p){let P=p;while(P*p<=n)P*=p;const m=Math.floor(n/P);if(m<2||m>12)return null;
 const k=Array.from({length:m},(_,i)=>m*pow(i+1,p-2,p)%p);
 return {m,P,unit:res(k,polyPair(n,k,p)[1],p)};}

function factor(a){const z=new Map();for(let d=2;d*d<=a;d++){while(a%d===0){z.set(d,(z.get(d)||0)+1);a/=d}}if(a>1)z.set(a,1);return z}
function period(p,m){
 const k=Array.from({length:m},(_,i)=>m*pow(i+1,p-2,p)%p);
 const F=new Map();
 let e=0, pp=1;while(pp<m){pp*=p;e++;}F.set(p,e);
 for(let d=1;d<m;d++)for(const [r,s] of factor(p**d-1))F.set(r,Math.max(F.get(r)||0,s));
 let L=1n;for(const [r,s] of F)L*=BigInt(r)**BigInt(s);
 if(polyPair(L,k,p)[1].length)throw Error("upper bound");
 for(const r of F.keys()){
   const R=BigInt(r);
   while(L%R===0n&&!polyPair(L/R,k,p)[1].length)L/=R;
 }
 if(polyPair(L,k,p)[1].length)throw Error("bad period");
 for(const r of F.keys())if(L%BigInt(r)===0n&&!polyPair(L/BigInt(r),k,p)[1].length)throw Error("not minimal");
 return L;
}
function divs(n){const z=[];for(let j=1;j<=n;j++)if(n%j===0)z.push(j);return z}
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

const data=[
 [9,2381,[5,7],[[11,2,6,5],[29,2,26,28],[61,3,43,30]]],
 [25,4027,[3,7,11],[[13,6,7,14280],[43,2,42,7]]],
 [49,2897,[3,5,11],[[109,2,6,36],[113,2,33,28]]],
 [225,5413,[],[[13,8,11,1092],[37,2,23,36],[67,4,28,4488],[73,3,11,888],[229,2,34,76]]]
];
let total=0, steps=0;
for(const [N,r,pool,bank] of data){
 const n=N*r*r;
 assert(prime(r)&&r>N&&Q3(n));
 assert([...pool,...divs(N).filter(prime)].every(p=>firstBand(n,p)));
 const unit=divs(N).map(d=>res(phi(d).map(a=>mod(a,r)),H(N,r),r));
 assert(unit[0]&&unit.slice(1).every(x=>x&&pow(x,(r-1)/2,r)===1));
 for(const [p,m,u,L] of bank){
  assert(prime(p)&&n%p&&L%r);
  const z=row(n,p);assert.equal(z.m,m);assert.equal(z.unit,u);
  assert.equal(pow(u,(p-1)/2,p),p-1);
  assert.equal(period(p,m),BigInt(L));
  const K=Array.from({length:m},(_,i)=>m*pow(i+1,p-2,p)%p);
  // Independent direct walk certifies the first return and residue at n mod L.
  let G=[],look=n%L;
  for(let i=1;i<=L;i++){
    G=rem([1,...G],K,p);
    assert.equal(!G.length,i===L);
    if(i===look)assert.equal(res(K,G,p),u);
    steps++;
  }
  assert(look>0);total++;
 }
 console.log({N,r,n,unit,bank});
}
assert.equal(total,12);
console.log({total,steps});
