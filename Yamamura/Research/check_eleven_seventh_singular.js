"use strict";
// Exact band-seven arithmetic. Node.js or hosted V8.

const p=11n,mods=[1n];
const P=k=>{while(mods.length<=k)mods.push(mods.at(-1)*p);return mods[k]};
const mod=(x,m)=>(x%m+m)%m;
function mp(a,k,m){let r=1n;for(;k;k>>=1n,a=a*a%m)if(k&1n)r=r*a%m;return r}
function inv(x,m){let a=m,b=mod(x,m),u=0n,v=1n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1n)throw Error('inverse');return mod(u,m)}
function binom(a,b){let u=1n;for(let i=1;i<=b;i++)u=u*BigInt(a-i+1)/BigInt(i);return u}
function sums(N,k){const out=[];for(let j=0;j<k;j++){let v=N**BigInt(j+1);for(let i=0;i<j;i++)v-=binom(j+1,i)*out[i];out.push(v/BigInt(j+1))}return out}
const prep=new Map();
function cached(k,x,o){
 const key=[k,x,o].join(),q=P(k),period=11*o;
 if(!prep.has(key)){
   const t=mp(BigInt(x),P(k-1),q),blocks=[];
   for(let r=1;r<=period;r++)if(r%11){
      const u=inv(BigInt(r),q),w=mp(t,BigInt(r),q);
      const a=[u*w%q],v=mod(-BigInt(period)*u,q);
      for(let j=1;j<k;j++)a.push(a.at(-1)*v%q);
      blocks.push([r,a]);
   }
   prep.set(key,blocks);
 }
 return prep.get(key)
}
function hs(N,k,x,o){
 const q=P(k),period=BigInt(11*o),Q=N/period,R=Number(N%period),lo=sums(Q,k),hi=sums(Q+1n,k);
 let v=0n;for(const [r,a] of cached(k,x,o)){const s=r<=R?hi:lo;for(let i=0;i<k;i++)v=(v+a[i]*s[i])%q}
 return v
}
function prefix(z,k,x,o){
 let a=0n;for(let j=0;j<k;j++)a+=P(j)*hs(z/P(k-1-j),k-j,x,o);
 return a%P(k)
}
function tree(x,o,m=7n){
 const rows=[[m]];
 for(let k=2;k<=100;k++){
   const a=rows.at(-1).flatMap(z=>Array.from({length:11},(_,b)=>11n*z+BigInt(b))).filter(z=>prefix(z,k,x,o)===0n);
   rows.push(a);if(!a.length)return rows;
 }
 throw Error('depth ≥100')
}

function rt(N){if(!N)return 0n;let x=1n<<BigInt(Math.ceil(N.toString(2).length/2));for(;;){const r=(x+N/x)>>1n;if(r>=x)return x;x=r}}
function actual(n,e,k,x,o){
 let A=e<k?P(e):0n;
 for(let j=0;j<=Math.min(e,k-1);j++)A+=P(j)*hs(n/P(e-j),k-j,x,o);
 return A%P(k)
}
function depth(actualAt,max){
 for(let k=2;k<=max;k++){const v=actualAt(k);if(v)return [k-1,Number(v/P(k-1))]}
 throw Error('too deep')
}
function shells(x,o,R){
 const found=[];let c=0;
 for(let e=1;e<=R.length-1;e++)for(const z of R[e-1])for(let b=0n;b<p;b++){
  const n=z*p+b, s=rt(n);
  if(s*s!==n||s%2n===0n)continue;
  const [v,u]=depth(k=>actual(n,e,k,x,o),R.length+3);c++;
  found.push([e,n.toString(),s.toString(),v,u]);
 }
 return {found,c};
}

const ck=(b,s)=>{if(!b)throw Error(s)};
const w=(x,m=11)=>(x%m+m)%m;
const trim=a=>{while(a.length&&a.at(-1)===0)a.pop();return a};
const mm=(x,k,m=11)=>Number(mp(BigInt(w(x,m)),BigInt(k),BigInt(m)));
function add(a,b,m=11){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>w((a[i]??0)+(b[i]??0),m)))}
const sc=(a,k,m=11)=>trim(a.map(t=>w(t*k,m)));
function mul(a,b,m=11){if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=w(c[i+j]+a[i]*b[j],m);return trim(c)}
function rem(a,b,p=11,quotient=false){
 a=trim(a.slice());const q=Array(Math.max(a.length-b.length+1,0)).fill(0);
 const u=b.at(-1)===1?1:Number(inv(BigInt(b.at(-1)),BigInt(p)));
 while(a.length>=b.length){const k=a.length-b.length,v=w(a.at(-1)*u,p);q[k]=v;for(let i=0;i<b.length;i++)a[i+k]=w(a[i+k]-v*b[i],p);trim(a)}
 if(quotient){ck(!a.length,'exact division');return trim(q)}return a
}
function res(a,b){if(!a.length||!b.length)return 0;const m=a.length-1,n=b.length-1,s=m*n%2?-1:1;
 if(!n)return mm(b[0],m);if(m<n)return w(s*res(b,a));const h=rem(a,b);return h.length?w(s*mm(b[n],m-h.length+1)*res(b,h)):0
}
function geos(n,R){
 if(!n)return [[],[1]];const [s,q]=geos(n>>1n,R);let a=rem(add(s,mul(q,s)),R),b=rem(mul(q,q),R);
 if(n&1n){a=rem(add(a,b),R);b=rem(mul(b,[0,1]),R)}return [a,b]
}
const U=[1,6,4,3,9,2,8],B=[6,5,6,1];
const chi=x=>[1,3,4,5,9].includes(w(x))?1:w(x)?-1:0;
function TR(d){
 let T=[1];if(d%5n===0n)T=[8,1];if(d%665n===0n)T=mul(T,B);
 return [T,rem(sc(U,7),T,11,true)]
}
function cc(d){
 const [T,R]=TR(d), c=Number((d-BigInt(T.length))%2n);
 const v=res(R,geos(d,R)[0]);
 if(T.length===1)return chi(v);
 const T1=T.slice(1).map((v,i)=>w(v*(i+1)));
 return chi(mm(7,c)*v*res(R,T)*res(T,T1)*res(T,[10,1]));
}
function pe(a,x){let y=0;for(let j=a.length-1;j>=0;j--)y=w(y*x+a[j]);return y}
function pm(a,k,R,m){let v=[1];for(;k;k=Math.floor(k/2),a=rem(mul(a,a,m),R,m))if(k%2)v=rem(mul(v,a,m),R,m);return v}
function cr(){
 for(let i=0;i<11;i++)ck(pe(B,i)!==0,'irreducible cubic');
 ck(String(pm([0,1],665,B,11))==='1','order divides');
 for(const f of [5,7,19])ck(String(pm([0,1],665/f,B,11))!=='1','exact order');
 const M=121;
 const A=pm([0,1],1+665*Number(mod(-inv(665n,11n),11n)),B,M);
 ck(String(pm(A,665,B,M))==='1','Teichmüller');
 const V=pm(A,121,B,M);
 function H(x,b){let y=[];for(let j=1;j<=b;j++)y=add(y,sc(pm(x,j,B,M),Number(inv(BigInt(j),121n)),M),M);return y}
 const h=H(A,7);ck(h.every(v=>v%11===0),'cubic singular');
 let S=[];for(let j=0;j<7;j++)S=add(S,pm(A,j,B,M),M);
 const base=add(h.map(v=>v/11),rem(mul(S,H(V,10),M),B,M));
 return Array.from({length:11},(_,b)=>{
   const g=add(base,rem(mul(pm(A,7,B,M),H(V,b),M),B,M));
   let D=[];const t=pm(A,11,B,M), n=(77+b)*11;
   ck(String(pm(t,121,B,M))===String(A),'inverse Frobenius lift');
   for(let i=11;i<=n;i+=11){
     const a=i%121===0?0:1,j=i/(a?11:121);
     D=add(D,sc(pm(t,i,B,M),Number(inv(BigInt(j),121n))*(a?11:1),M),M);
   }
   ck(D.every(x=>x%11===0)&&String(trim(D.map(x=>x/11)))===String(trim(g.map(x=>x%11))),'unblocked cubic digit');
   const N=pm(g,133,B,11);ck(N.length===1,'nonzero Frobenius norm');return N[0]
 });
}
const cubic=cr();
function digits(n,e,x,o,max){return depth(k=>actual(n,e,k,x,o),max)}
function local(s){
 const n=s*s;let e=0;while(P(e+1)<=n)e++;
 ck(n>=7n*P(e)&&n<8n*P(e),'band 7');
 let s0=s,a=0;while(s0%p===0n){s0/=p;a+=2}
 const d=s0*s0,b=Number(n/P(e-1)-77n);
 const id=digits(n,e,1,1,30), lin=d%5n? [0,1]:digits(n,e,3,5,23);
 const d3=d%665n?0:3, u3=d3?cubic[b]:1;
 if(a)ck(id[0]<=e-a&&lin[0]<=e-a,'actual tame depth on ramified row');
 return {n:String(n),a,e,b,id,lin,d3,parity:(lin[0]+d3)%2,unit:cc(d)*chi(lin[1]*u3)}
}
function hard(n){const k=1n<<BigInt(n.toString(2).length-1);return 2n*n>=3n*k&&4n*n<7n*k}


const R1=tree(1,1),R3=tree(3,5);
const countRows=a=>a.map(b=>b.length).join(',');
ck(Array.from({length:10},(_,i)=>BigInt(i+1)).filter(z=>prefix(z,1,1,1)===0n).join(',')==='3,7,10','identity leading zeros');
ck(countRows(tree(1,1,3n))==='1,0'&&countRows(tree(1,1,10n))==='1,4,2,2,0','other harmonic branches');
ck(countRows(R1)==='1,4,8,9,18,38,24,26,27,26,35,39,33,40,40,40,32,39,47,34,20,10,12,6,4,4,4,5,3,0','identity tree');
ck(countRows(R3)==='1,2,4,5,6,7,4,4,3,2,1,2,2,2,4,4,6,8,6,4,1,1,0','linear tree');
for(const R of [R1,R3])ck(!R.flat().some(n=>{const s=rt(n);return (s&1n)&&s*s===n}),'square zero prefix');
ck(JSON.stringify(shells(1,1,R1).found)===JSON.stringify([[1,"81","9",1,4],[2,"961","31",2,3]]),'identity last constant probes');
ck(JSON.stringify(shells(3,5,R3).found)===JSON.stringify([[1,"81","9",1,3]]),'split last constant probes');
function raw(n,e,k,x){
 const M=P(k),Q=P(e);
 let r=Q%M,t=mp(BigInt(x),P(k-1),M),z=1n;
 for(let i=1n;i<=n;i++){
  z=z*t%M;
  let u=i,s=Q;
  while(u%p===0n){u/=p;s/=p;}
  if(s%M)r=(r+s*z*inv(u,M))%M;
 }
 return r;
}
let digitsChecked=0,complements=0;
for(const [x,o] of [[1,1],[3,5]])for(let e=1;e<=3;e++)for(let b=0n;b<p;b++){
 const n=7n*P(e)+b*P(e-1)+1n;
 for(let k=2;k<=5;k++){
  ck(actual(n,e,k,x,o)===raw(n,e,k,x),'unblocked direct split value');digitsChecked++;
 }
}
for(let s=3n;s<145n;s+=2n){
 if(s%p===0n)continue;
 const d=s*s,[T,R]=TR(d), C=rem(Array(Number(d)).fill(1),T,11,true);
 ck(chi(res(C,[0,...U]))===cc(d),'direct complementary resultant');complements++;
}
{
 const d=665n**2n,[T,R]=TR(d),C=rem(Array(Number(d)).fill(1),T,11,true);
 ck(chi(res(C,[0,...U]))===cc(d),'full cubic complementary resultant');complements++;
}
for(const [s,depthId,depthSplit,f,parity,unit] of [
 [1686281243247679430943330060513607n,29,0,0,0,-1],
 [36628655334117389713695523215n,1,22,3,1,1],
 [3553n,1,0,0,0,-1],[3575n,1,2,0,0,-1],[3619n,1,0,0,0,1]
]){
 const r=local(s);
 ck(hard(s*s)&&r.id[0]===depthId&&r.lin[0]===depthSplit&&r.d3===f&&r.parity===parity&&r.unit===unit,'hard degree '+s);
}
console.log('PASS: 628 identity nodes, 79 weighted nodes, '+digitsChecked+' independent split evaluations, 11 unblocked cubic digits, '+complements+' Euclidean complementary resultants, 5 hard cases.');
