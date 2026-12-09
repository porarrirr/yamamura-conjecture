'use strict';
const assert=require('node:assert/strict');
function eq(a,b){assert.equal(JSON.stringify(a),JSON.stringify(b))}
const q=127,g=3;
function ipow(a,n,p){let z=1;while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2)}return z}
function cosets(d){return Array.from({length:d},(_,i)=>Array.from({length:126/d},(_,k)=>ipow(g,i+d*k,q)))}
assert([2,3,7].every(p=>ipow(g,126/p,q)!==1));
assert.equal(ipow(2,7,q),1);
const C=cosets(3);
const L=C.map(A=>C.map(B=>{
 const t=Array(q).fill(0);
 for(const a of A)for(const b of B)t[(a+b)%q]++;
 return C.map(D=>{assert(D.every(a=>t[a]===t[D[0]]));return t[D[0]]-t[0]});
}));
const matrix=v=>L.map((_,i)=>L.map((_,j)=>v.reduce((s,a,k)=>s+a*L[k][j][i],0)));
function det(M){const [[a,b,c],[d,e,f],[g,h,i]]=M;return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)}
const split=[2,3,5,7,11,13,17,19,23].filter(p=>ipow(p,42,q)===1);
eq(split,[2,5,19]);
const generators=[[-44,-33,-35],[-31,-31,-27],[-11,-9,-9]];
eq(generators.map(v=>det(matrix(v))),[2,-5,19]);
const U=matrix([99,131,81]);assert.equal(det(U),-1);
let pairTrace=0;
for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)pairTrace+=U[i][i]*U[j][j]-U[i][j]*U[j][i];
assert.equal(pairTrace,-49209);

// Independent modulo-8 evaluation of the joint word in #491.
const one=[1,0,0,0,0,0,0],xx=[0,1,0,0,0,0,0];
function add(a,b){return a.map((x,i)=>(x+b[i])&7)}
function scale(a,c){return a.map(x=>(x*c)&7)}
function mul(a,b){
 const t=Array(13).fill(0);
 for(let i=0;i<7;i++)for(let j=0;j<7;j++)t[i+j]+=a[i]*b[j];
 for(let i=12;i>=7;i--){t[i-7]-=t[i];t[i-6]-=t[i];}
 return t.slice(0,7).map(x=>x&7);
}
function power(a,n){let z=one;while(n){if(n&1)z=mul(z,a);a=mul(a,a);n>>=1;}return z}
const z=power(xx,128);
eq(power(z,127),one);assert(z.some((x,i)=>x!==one[i]));
const zz=k=>power(z,((k%q)+q)%q);
const word=cosets(18).map(A=>{
 let r=scale(one,5);
 for(const j of A){
  let t=add(one,scale(add(zz(-2*j),scale(zz(2*j),3)),2));
  t=add(t,scale(add(add(zz(-3*j),zz(-j)),zz(j)),4));
  r=mul(r,t);
 }
 assert(r.slice(1).every(x=>!x));return r[0];
});
eq(word,[3,7,5,5,3,1,3,7,5,3,3,5,1,7,5,3,3,1]);
const cubic=[0,1,2].map(i=>word.reduce((t,v,j)=>j%3===i?t*v%8:t,1));
eq(cubic,[5,5,1]);

function solve(k,sgn){
 const x=Array(18).fill(0);
 for(let s=0;s<18;s++){
  if(x[s])continue;
  x[s]=1;
  let t=(s+k)%18;
  for(;t!==s;t=(t+k)%18)x[t]=sgn*word[t]*x[(t+18-k)%18]%8;
  if(x[s]!==sgn*word[s]*x[(s+18-k)%18]%8)return null;
 }
 eq(x.map((a,i)=>sgn*a*x[(i+18-k)%18]%8),word);
 return x;
}
let possible=0, excluded=0;
for(let i=0;i<18;i++)for(let j=i+1;j<18;j++){
 const k=j-i;
 const x=solve(k,k%2===0?7:1);
 assert.equal(!!x,k%3!==0);
 if(x)possible++;else if(k!==9)excluded++;
}
assert.equal(possible,108);assert.equal(excluded,36);
console.log({split,generators,pairTrace,word,cubic,possible,excluded});
