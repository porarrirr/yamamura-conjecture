
'use strict';
// Exact tests for the negative-pair injection and CRT conditioning.
const ck=(b,l)=>{if(!b)throw Error(l)};
function mp(a,n,p){let x=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)x=x*a%p;return x}
function prime(p){if(p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true}
function factors(n){const a=[];for(let j=2;j<=n;j++)if(n%j===0){a.push(j);while(n%j===0)n/=j}return a}
function ord(p){let a=p-1;for(const j of factors(a))while(a%j===0&&mp(2,a/j,p)===1)a/=j;return a}
const ch=(x,p)=>{const y=mp(x%p,(p-1)/2,p);return y===p-1?-1:y};
const mod=(a,p)=>(a%p+p)%p;
const rows=[];
for(let p=5;p<=5200;p+=2)if(prime(p)){
 const o=ord(p),Q=factors(o).at(-1);
 if(Q>2&&p**3<Q**5)rows.push({p,Q,o,b:o/Q});
}
let cosets=0,pairs=0,winByS=0,reflectionControl=null;
for(const {p,Q,o} of rows){
 let k=2;while(ch(k,Q)!==-1)k++;
 ck(k<Q,'quadratic exponent nonresidue');
 const H=Array(Q).fill(1),h=mp(2,o/Q,p);for(let i=1;i<Q;i++)H[i]=H[i-1]*h%p;
 ck(new Set(H).size===Q&&H.at(-1)*h%p===1,'subgroup order');
 const qr=new Uint8Array(Q);for(let s=1;s<Q;s++)qr[s*s%Q]=1;
 const seen=new Uint8Array(p);
 for(let u=1;u<p;u++)if(!seen[u]){
  const A=H.map(x=>{const a=u*x%p;seen[a]=1;return ch(3*(1+a),p)});
  let n=0,w=0;const mapped=new Uint8Array(Q);
  for(let v=1;v<Q;v++){
   if(qr[v]&&A[v]===-1)w++;
   if(A[v]===-1&&A[k*v%Q]===-1){
    n++;const t=qr[v]?v:k*v%Q;
    ck(qr[t]&&A[t]===-1,'maps to a negative square exponent');mapped[t]++;
   }
  }
  ck(mapped.every(x=>x<=2)&&2*w>=n,'negative-pair fibre bound');
  let direct=0;for(let s=1;s<Q;s++)if(ch(3*(1+u*H[s*s%Q]%p),p)===-1)direct++;
  ck(direct===2*w,'independent root count');
  cosets++;pairs+=Q-1;winByS+=direct;
 }
 if(p===107){
  const v=H.map(x=>ch(3*(1+mod(-x,p)),p));
  let reflected=0,n=0,w=0;
  for(let i=1;i<Q;i++){
   if(v[i]===-1&&v[Q-i]===-1)reflected++;
   if(v[i]===-1&&v[k*i%Q]===-1)n++;
   if(v[i]===-1&&qr[i])w+=2;
  }
  ck(reflected===0&&n>0&&w>=n,'old reflection fails');
  reflectionControl={p,Q,k,negativePairs:n,negativeRoots:w};
 }
}
ck(reflectionControl!==null,'reflection control present');
const d=400n*192000n;
const M=196n*192000n+800n*(52800n-7260n+1331n);
ck(M*100n<98n*d,'prime selection loss < .98');
ck(2n*63n-125n===1n,'Burgess margin 1/250');
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function crt(a,m,b,n){for(let z=a;z<m*n;z+=m)if(z%n===b)return z;throw Error('crt')}
const [A,B]=[107,167].map(p=>rows.find(r=>r.p===p));
let crtChecks=0,unitBaselines=0;
const witness=(s,R)=>ch(3*(1+mp(2,(s%R.o)**2%R.o,R.p)),R.p)===-1;
for(const m of [12,24,60]){
 const D=m;ck(D%A.b===0&&D%B.b===0&&gcd(D,A.Q*B.Q)===1,'conditioned CRT modulus');
 for(let s0=1;s0<D;s0++)if(gcd(s0,D)===1){
  const aa=Array.from({length:A.Q},(_,i)=>witness(crt(s0%A.b,A.b,i,A.Q),A));
  const bb=Array.from({length:B.Q},(_,i)=>witness(crt(s0%B.b,B.b,i,B.Q),B));
  let misses=0;
  for(let x=1;x<A.Q;x++)for(let y=1;y<B.Q;y++){
   const z=crt(s0,D,crt(x,A.Q,y,B.Q),A.Q*B.Q);
   const u=witness(z,A),v=witness(z,B);
   ck(u===aa[x]&&v===bb[y]&&gcd(z,D*A.Q*B.Q)===1,'conditioned signs');
   if(!u&&!v)misses++;
  }
  ck(misses===aa.slice(1).filter(v=>!v).length*bb.slice(1).filter(v=>!v).length,'product of misses');
  crtChecks+=(A.Q-1)*(B.Q-1);unitBaselines++;
 }
}
console.log(JSON.stringify({rows:rows.length,cosets,pairs,winByS,crtChecks,unitBaselines,reflectionControl}));
