"use strict";
// Exact arithmetic controls for the polylogarithmic band-window sieve.
function ok(x){if(!x)throw Error("control failed");}
function g(a,b){while(b)[a,b]=[b,a%b];return a;}
function prime(n){if(n<2)return false;for(let d=2;d*d<=n;++d)if(n%d===0)return false;return true;}
function pow(a,n,m){let r=1;while(n){if(n%2)r=r*a%m;a=a*a%m;n=Math.floor(n/2);}return r;}
function neg(p,s){return pow(3*(1+pow(2,s*s%(p-1),p))%p,(p-1)/2,p)===p-1;}
function comb(n,k){let c=1n;for(let i=1;i<=k;++i)c=c*BigInt(n-i+1)/BigInt(i);return c;}
function es(a,k){const t=[1n,...Array(k).fill(0n)];for(let x of a)for(let j=k;j>0;--j)t[j]+=BigInt(x)*t[j-1];return t[k];}
let bands=0, residues=0, orderBad=0, sideBad=0, cross=0, samples=0, spacing=0, constants=0;
// T=37, odd roots in [37,39], use a deliberately small common cofactor.
for(let s of [37,39])for(let p of [509,521,557,569,593,617,641,653,677]){
 if(!prime(p)||2*p>s*s||s*s>=3*p)continue;
 ok(BigInt(s)**2n>=2n*BigInt(p)&&BigInt(s)**2n<3n*BigInt(p)); ++bands;
}
// Actual common-cofactor bins, including a B sharing part/all of the cofactor,
// a forced exclusion Q|B, and affine progressions (e.g. roots 3t+2).
for(let a of [2,4,6,10,12]) for(let Q=31;Q<=229;++Q) {
 const p=a*Q+1;if(!prime(Q)||!prime(p))continue;
 if(pow(2,a,p)===1){++orderBad;continue;}
 for(let B of [2,a,2*a,2*Q,a*Q,4*a+2]){
  if(B%Q===0){++sideBad;continue;}
  const m=B*a/g(B,a);ok(g(m,Q)===1);
  for(const c of [1,7])for (const [u,v] of [[1,0],[3,2]]) {
   let d=0,d1=0;for(let x=0;x<Q;++x) {
    const s=u*(c+m*x)+v;
    ok(neg(p,s)===neg(p,u*(c+m*(x+Q))+v));
    if(neg(p,s))++d;
    if(neg(p,u*c+v+u*m*((x*7+3)%Q)))++d1;
    ++residues;
   }
   ok(d===d1);
  }
 }
}
// Exact centered tensor products: numerator f_i(x)=a_i-Q_i 1_(x<a_i).
const qs=[5,7,11,13], A=[1,2,3,4], N=qs.reduce((u,v)=>u*v,1);
const subsets=[3,5,6,9,10,12,7,11,13,14];
const vals=(x,mask)=>qs.reduce((u,q,i)=>(mask>>i&1)?u*BigInt(A[i]-(x%q<A[i]?q:0)):u,1n);
for(let i=0;i<subsets.length;++i)for(let j=i;j<subsets.length;++j){
 let t=0n;for(let x=0;x<N;++x){t+=vals(x,subsets[i])*vals(x,subsets[j]);++cross;}
 let ref=i===j?qs.reduce((u,q,b)=>u*BigInt((subsets[i]>>b&1)?q*A[b]*(q-A[b]):q),1n):0n;
 ok(t===ref);
}
const fr=[];
for(let mask of subsets){
 let q=qs.reduce((u,p,b)=>(mask>>b&1)?u*p:u,1);
 for(let n=1;n<q;++n)if(g(n,q)===1)fr.push([n,q]);
}
fr.sort(([a,b],[c,d])=>a*d-c*b);
for(let j=0;j<fr.length;++j){const [a,b]=fr[j], [c,d]=fr[(j+1)%fr.length];
 const gap=c*b-a*d+(j+1===fr.length?b*d:0);
 ok(gap>=1); ++spacing;}
// For q-density lower bound 1/5, f=1-5B. More generally test unequal
// hit weights <=5 using the absolute elementary-symmetric expansion.
for(let L of [100,151,253,401])for(let k=1;k<=7;++k){
 const r=Math.floor(L/(20*k));
 for(let j=0;j<=r;++j){
  const row=Array.from({length:L},(_,i)=>i<j?1-(3+i%3):1);
  ok(2n*es(row,k)>comb(L,k));++samples;
 }
}
// BT mass coefficient: log(1+x) <= x, use x=102/399 and the alternating
// cubic upper bound to get .498+2 log(.501/.399)<.96 using integers.
const x=102n,y=399n;
const den=6n*y**3n, num=6n*x*y*y-3n*x*x*y+2n*x**3n;
ok(498n*den+2000n*num<960n*den); ++constants;
for(const [a,b,c,d] of [[498,1000,499,1000],[800,1000,999,1000],[755,1000,999,1000]]){
 ok(a*d<b*c);++constants;
}
console.log(JSON.stringify({bands,residues,orderBad,sideBad,cross,samples,spacing,constants}));
