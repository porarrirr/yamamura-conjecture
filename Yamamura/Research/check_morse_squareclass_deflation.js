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

const bm=(x,m)=>(x%m+m)%m;
const derivative=(f,p)=>trim(f.slice(1).map((a,i)=>a*(i+1)%p));
function gcd(a,b,p){while(b.length)[a,b]=[b,rem(a,b,p)];const v=pow(a.at(-1),p-2,p);return a.map(x=>x*v%p)}
function quot(a,b,p){let f=a.slice(),q=Array(a.length-b.length+1).fill(0);
 for(let i=q.length-1;i>=0;i--){q[i]=f[i+b.length-1];for(let j=0;j<b.length;j++)f[i+j]=mod(f[i+j]-q[i]*b[j],p)}
 assert(f.every(x=>!x));return q}
function product(a,b,p){let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return trim(c)}
const chi=(u,p)=>pow(u,(p-1)/2,p)===1?1:-1;
function factorParity(B,p){
 if(B.length<2)return 1;
 let X=rem([0,1],B,p),v=X,sgn=1;
 for(let d=1;B.length>1;d++){
  let w=[1],z=v;for(let e=p;e;e=Math.floor(e/2)){if(e%2)w=rem(product(w,z,p),B,p);z=rem(product(z,z,p),B,p)}
  v=w;
  const y=trim(Array.from({length:Math.max(v.length,X.length)},(_,i)=>mod((v[i]||0)-(X[i]||0),p)));
  const D=gcd(B,y,p),k=D.length-1;assert.equal(k%d,0);
  if(d%2===0&&(k/d)%2)sgn=-sgn;
  B=quot(B,D,p);if(B.length<=1)break;
  v=rem(v,B,p);X=rem(X,B,p);
 }
 return sgn;
}
function bgcd(a,b){while(b)[a,b]=[b,a%b];return a}
function harmonic(n){let L=1n;for(let j=1n;j<=BigInt(n);j++)L=L*j/bgcd(L,j);return [L,...Array.from({length:n},(_,i)=>L/BigInt(i+1))]}
function exact(n,A){
 const d=n-1, V=Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=> (A[(i-j+n)%n]||0n)+((i===j)?A[n]:0n)-(A[n-1-j]||0n)));
 let prev=1n,sg=1n;
 for(let j=0;j<d-1;j++){
  let k=j;while(k<d&&!V[k][j])k++;
  if(k===d)return 0n;
  if(k!==j){[V[j],V[k]]=[V[k],V[j]];sg=-sg}
  const u=V[j][j];
  for(let i=j+1;i<d;i++)for(let k=j+1;k<d;k++){const x=V[i][k]*u-V[i][j]*V[j][k];assert.equal(x%prev,0n);V[i][k]=x/prev}
  for(let i=j+1;i<d;i++)V[i][j]=0n;prev=u;
 }
 return sg*V[d-1][d-1]*BigInt(n)*((n*(n-1)/2)%2?-1n:1n)
}
function dryFactor(S,p){
 const ans=[];
 for(let x=0;x<p&&S.length>1;x++){
  let z=0;for(let j=S.length-1;j>=0;j--)z=(z*x+S[j])%p;
  if(!z){const f=[mod(-x,p),1];ans.push(f);S=quot(S,f,p)}
 }
 if(S.length>1){assert(S.length<=4);ans.push(S)}
 return ans;
}
function liftInfo(A,n,f,p){
 const P=BigInt(p),K=5,M=P**BigInt(K),d=f.length-1;
 function rr(a){
  a=a.slice();
  for(let i=a.length-1;i>=d;i--){
   const c=bm(a[i],M);for(let j=0;j<d;j++)a[i-d+j]=bm(a[i-d+j]-c*BigInt(f[j]),M);
  }
  return Array.from({length:d},(_,i)=>bm(a[i]||0n,M));
 }
 function times(a,b){
  const c=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return rr(c)
 }
 function pp(a,k){
  let z=rr([1n]);while(k){if(k&1n)z=times(z,a);a=times(a,a);k>>=1n;}return z
 }
 const t=Math.ceil(K/d)*d;
 const xi=pp(rr([0n,1n]),P**BigInt(t));
 assert.equal(pp(xi,BigInt(n)).join(','),rr([1n]).join(','));
 let v=rr([0n]);for(let i=A.length-1;i>=0;i--){v=times(v,xi);v[0]=bm(v[0]+A[i],M)}
 let e=0;while(v.every(c=>c%P===0n)&&e<K){e++;v=v.map(c=>c/P)}
 assert(e>0&&e<K);
 const h=trim(v.map(c=>Number(c%P)));
 const a2=trim(A.slice(2).map((c,i)=>Number(bm(c*BigInt((i+1)*(i+2)),P))));
 const den=res(f,a2,p);assert(den);
 return [e*d,mod(res(f,h,p)*pow(mod(-2,p),d,p)*pow(den,p-2,p),p),d,e];
}
function check(n,A,p,D){
 const f=A.map(c=>Number(bm(c,BigInt(p))));
 const mon=f.map(c=>c*pow(f.at(-1),p-2,p)%p);
 const S=gcd(mon,derivative(mon,p),p);
 const B=quot(mon,product(S,S,p),p);
 const bb=B.length>1? mod(res(B,derivative(B,p),p)*(((B.length-1)*(B.length-2)/2)%2?-1:1),p):1;
 assert(bb);assert.equal(factorParity(B,p),chi(bb,p));
 let d=0,u=bb,info=[];
 for(const f of dryFactor(S,p)){const a=liftInfo(A,n,f,p);info.push(a);d+=a[0];u=u*a[1]%p}
 let e=0,z=D;const P=BigInt(p);assert(z!==0n);
 while(z%P===0n){z/=P;e++}
 assert.equal(d,e);assert.equal(chi(u,p),chi(Number(bm(z,P)),p));
 return info;
}
let rows=0,singular=0,nonlinear=0,deep=0;
for(const n of [5,7,9,13,15,21,25,27,33,41,49]){
 const A=harmonic(n),D=exact(n,A);
 for(let p=n+2;p<=151;p+=2)if(prime(p)){
  const info=check(n,A,p,D);
  rows++;if(info.length)singular++;if(info.some(a=>a[2]>1))nonlinear++;if(info.some(a=>a[3]>1))deep++;
 }
}
const n=25,p=31,A=harmonic(n);let shift=null;
for(let j=1;j<p;j++){
 const B=A.slice();B[0]+=BigInt(j*p);
 const out=check(n,B,p,exact(n,B));
 if(out.some(a=>a[3]>1)){shift=[j,out];break}
}
assert.equal(JSON.stringify([rows,singular,nonlinear,deep,shift]),JSON.stringify([308,7,1,0,[20,[[1,13,1,1],[2,18,1,2]]]]));
console.log({rows,singular,nonlinear,deep,shift});
