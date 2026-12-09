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
function center(A,n,f,p){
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
 return [e,v.map(c=>c*P**BigInt(e-1))];
}

function splitData(n,A,p){
 const P=BigInt(p), f=A.map(c=>Number(bm(c,P)));
 const mon=f.map(c=>c*pow(f.at(-1),p-2,p)%p);
 const S=gcd(mon,derivative(mon,p),p);
 const B=quot(mon,product(S,S,p),p);
 const b=B.length-1;
 const bb=b<2?1:mod(res(B,derivative(B,p),p)*(b*(b-1)/2%2?-1:1),p);
 const curv=derivative(derivative(f,p),p);
 const C=mod(bb*pow(mod(-2,p),S.length-1,p)*pow(res(S,curv,p),p-2,p),p);
 const factors=dryFactor(S,p).map(h=>({h,v:center(A,n,h,p)[1]}));
 return {C,V:S.length-1,factors};
}
function rowAt(F,D,J,k,p){
 let unit=1,v=0;const P=BigInt(p),U=P**BigInt(k);
 const active=[];
 for(const {h,v:c} of F){
  const a=c.slice();a[0]+=D+U*BigInt(J);
  assert(a.every(x=>x%U===0n));
  const words=trim(a.map(x=>Number(bm(x/U,P))));
  if(!words.length)active.push({h,v:c});
  else{v+=(h.length-1)*k;unit=unit*res(h,words,p)%p;}
 }
 return {unit,v,active,newD:D+U*BigInt(J)};
}
function addFrac(x,y){
 const a=x[0]*y[1]+y[0]*x[1],b=x[1]*y[1],g=bgcd(a,b);
 return [a/g,b/g];
}
function mass(A,p){
 let nodes=0,leaves=0,tails=0,max=0;
 function f(F,D,C,V,k){
  max=Math.max(k,max);
  if(F.length===0){leaves++;return [V%2===0&&chi(C,p)===1?1n:0n,1n]}
  if(F.length===1&&F[0].h.length===2){
   tails++;
   return [BigInt((V+k)%2?1:p),BigInt(2*(p+1))];
  }
  assert(k<4);nodes++;
  let e=[0n,1n];
  for(let j=0;j<p;j++){
   const a=rowAt(F,D,j,k,p);
   e=addFrac(e,f(a.active,a.newD,C*a.unit%p,V+a.v,k+1));
  }
  const den=e[1]*BigInt(p),g=bgcd(e[0],den);
  return [e[0]/g,den/g];
 }
 const fraction=f(A.factors,0n,A.C,A.V,0);
 return {fraction:fraction.map(String),nodes,leaves,tails,max};
}
function exactClass(D,p){
 if(!D)return null;
 const P=BigInt(p);let v=0;
 while(D%P===0n){D/=P;v++}
 return [v,chi(Number(bm(D,P)),p)];
}
function rowClass(A,j,p){
 let F=A.factors,D=0n,C=A.C,V=A.V;
 for(let k=0;k<4;k++){
  const j0=Number(bm((BigInt(j)-D)/BigInt(p)**BigInt(k),BigInt(p)));
  const a=rowAt(F,D,j0,k,p);
  C=C*a.unit%p;V+=a.v;F=a.active;D=a.newD;
  if(!F.length)return [V,chi(C,p)];
 }
 return null;
}
let shifted=0;
const expected={25:['449','992'],21:['20','41'],27:['0','1'],49:['1','1']};
for(const [n,p] of [[25,31],[21,41],[27,41],[49,71]]){
 const A=harmonic(n),data=splitData(n,A,p);
 const stats=mass(data,p);
 assert.equal(JSON.stringify(stats.fraction),JSON.stringify(expected[n]));
 for(let t=0;t<p;t++){
  const pred=rowClass(data,t,p);
  if(pred===null)continue;
  const B=A.slice();B[0]+=BigInt(p*t);
  assert.equal(JSON.stringify(exactClass(exact(n,B),p)),JSON.stringify(pred));shifted++;
 }
 console.log({n,p,stats,active:data.factors.map(z=>[z.h,z.v.map(String)])});
}
assert.equal(shifted,184);
console.log({shifted});
