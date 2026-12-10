'use strict';
const assert=(x,s)=>{if(!x)throw Error(s);};
const mod=(x,p)=>(x%p+p)%p;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const bigGcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const power=(a,e,p)=>{let z=1;for(;e;e=Math.floor(e/2)){if(e%2)z=z*a%p;a=a*a%p;}return z;};
const factors=n=>{const z=[];for(let q=2;q*q<=n;q++)if(n%q===0){z.push(q);while(n%q===0)n/=q;}return n>1?[...z,n]:z;};
const divisors=n=>{const q=[];for(let d=1;d*d<=n;d++)if(n%d===0){q.push(d);if(d*d!==n)q.push(n/d);}return q.sort((a,b)=>a-b);};
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const pgcd=(a,b,p)=>{a=trim(a.slice());b=trim(b.slice());while(b.length){
 const q=power(b.at(-1),p-2,p);
 for(let j=a.length-b.length;j>=0;j--){const c=a[j+b.length-1]*q%p;if(c)for(let k=0;k<b.length;k++)a[j+k]=mod(a[j+k]-c*b[k],p);}
 [a,b]=[b,trim(a)];
 }const q=power(a.at(-1),p-2,p);return a.map(c=>c*q%p);};
const invTable=(p,n)=>{const I=new Uint32Array(n+1);I[1]=1;for(let i=2;i<=n;i++)I[i]=p-(Math.floor(p/i)*I[p%i])%p;return I;};
const poly=(I,n,f,r,d,p)=>{const b=Array(d).fill(0);if(r===0)b[0]=1;for(let k=r||f,j=r?0:1;k<=n;k+=f,j++){const i=j%d;b[i]+=I[k];if(b[i]>=p)b[i]-=p;}return b;};
const phi=[];
for(const d of [63,189]){
 phi[d]=Array((d/7)*4+1).fill(0);
 [1,-1,0,1,-1,0,1,0,-1,1,0,-1,1].forEach((v,i)=>phi[d][d/21*i]=v);
}
const sieve=B=>{const a=new Uint8Array(B+1);a.fill(1,2);for(let p=2;p*p<=B;p++)if(a[p])for(let v=p*p;v<=B;v+=p)a[v]=0;return a;};
const prep=(n,d)=>{
 assert(n%d===0,'complete progressions');
 const C=[];
 for(let r=1;r<=d;r++){
   const make=(a,b)=>{
    if(b-a===1)return [1n,BigInt(r+d*a)];
    const c=(a+b)>>1;
    const [l,u]=make(a,c),[m,v]=make(c,b);
    return [l*v+m*u,u*v];
   };
   C[r%d]=make(0,n/d);
 }
 return C;
};

const cutMod=(x,m)=>(x%m+m)%m;
const invMod=(a,m)=>{let b=m,u=1n,v=0n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}assert(a===1n,'unit modular coefficient');return cutMod(u,m);};
const product=xs=>{let t=xs.slice();while(t.length>1){const q=[];for(let i=0;i<t.length;i+=2)q.push(t[i]*(t[i+1]??1n));t=q;}return t[0]??1n;};
const foldedMod=(C,m)=>{
 const Q=C.map(([u])=>u%m),P=C.map(([,v])=>v%m),pref=[1n];
 for(const v of P)pref.push(pref.at(-1)*v%m);
 let u=invMod(pref.at(-1),m);
 for(let i=P.length-1;i>=0;i--){Q[i]=Q[i]*(u*pref[i]%m)%m;u=u*P[i]%m;}
 Q[0]=(Q[0]+1n)%m;return Q;
};
const possible=(a,b,m,stats)=>{
 a=trim(a.map(x=>cutMod(x,m)));b=trim(b.map(x=>cutMod(x,m)));
 while(b.length){
  const c=b.at(-1),g=bigGcd(c,m);
  if(g!==1n){
   stats.splits++;
   return possible(a,b,g,stats)*possible(a,b,m/g,stats);
  }
  if(b.length===1)return 1n;
  const q=invMod(c,m);
  for(let j=a.length-b.length;j>=0;j--){const w=a[j+b.length-1]*q%m;if(w)for(let k=0;k<b.length;k++)a[j+k]=cutMod(a[j+k]-w*b[k],m);}
  [a,b]=[b,trim(a)];
 }
 return a.length>1?m:1n;
};
const scanCRT=(C,ps,Q=128)=>{
 const hit=[],stats={splits:0,batches:0};
 for(let i=0;i<ps.length;i+=Q){
  const vec=ps.slice(i,i+Q),m=product(vec.map(BigInt));stats.batches++;
  const A=foldedMod(C,m);
  const g=possible(phi[189].map(BigInt),A,m,stats);
  if(g!==1n)for(const p of vec)if(g%BigInt(p)===0n)hit.push(p);
 }
 return {count:ps.length,hit,...stats};
};
const nicePrimes=(lo,hi)=>{
 const mask=new Uint8Array(hi-lo+1);mask.fill(1);
 const b=sieve(Math.floor(Math.sqrt(hi)));
 for(let p=2;p<b.length;p++)if(b[p]){
  let k=Math.max(p*p,Math.ceil(lo/p)*p);
  for(;k<=hi;k+=p)mask[k-lo]=0;
 }
 const out=[];
 for(const r of [1,4,16]){
  let p=lo+mod(r-lo,63);for(;p<=hi;p+=63)if(p>=2&&mask[p-lo])out.push(p);
 }
 return out.sort((a,b)=>a-b);
};

const pivotTerms=phi[189].flatMap((x,i)=>x&&i<108?[[i,BigInt(x)]]:[]);
const reduce189=(a,m)=>{
 a=a.slice();
 for(let j=a.length-1;j>=108;j--)if(a[j]){
  const z=a[j];for(const [i,v] of pivotTerms)a[j-108+i]=cutMod(a[j-108+i]-v*z,m);
 }
 return trim(a.slice(0,108));
};
const norm189=(v,m)=>{
 const shift=BigInt(2*m.toString(2).length+8),mask=(1n<<shift)-1n;
 const pack=a=>{let z=0n;for(let i=a.length-1;i>=0;i--)z=(z<<shift)|a[i];return z;};
 const mult=(a,b)=>{
  if(!a.length||!b.length)return [];
  let z=pack(a)*pack(b);
  const v=Array(a.length+b.length-1);
  for(let i=0;i<v.length;i++){v[i]=(z&mask)%m;z>>=shift;}
  assert(z===0n,'Kronecker multiplication');return reduce189(v,m);
 };
 const conj=(a,g)=>{
  const b=Array(189).fill(0n);
  for(let i=0;i<a.length;i++)b[i*g%189]=a[i];return reduce189(b,m);
 };
 let a=reduce189(v,m);
 // 29 = 2 mod 27, 1 mod 7; 136 = 1 mod 27, 3 mod 7.
 for(const [g,s,r] of [[29,9,2],[29,3,3],[29,1,3],[136,3,2],[136,1,3]]){
  let q=a;
  for(let k=1;k<r;k++)q=mult(q,conj(a,power(g,s*k,189)));
  a=q;
 }
 assert(a.length<=1,'norm lands in scalar ring');return a[0]??0n;
};
const scanNorm=(C,ps,Q=128)=>{
 const hit=[];
 for(let i=0;i<ps.length;i+=Q){
  const vec=ps.slice(i,i+Q),m=product(vec.map(BigInt));
  const g=bigGcd(norm189(foldedMod(C,m),m),m);
  if(g!==1n)for(const p of vec)if(g%BigInt(p)===0n)hit.push(p);
 }
 return {count:ps.length,hit,batches:Math.ceil(ps.length/Q)};
};
const powerBig=(a,e,M)=>{let r=1n;while(e){if(e&1n)r=r*a%M;a=a*a%M;e>>=1n;}return r;};
const splitProduct=(A,p,t)=>{
 const P=BigInt(p),M=P**BigInt(t);
 let w=2;while(w<p&&(power(w,189,p)!==1||power(w,63,p)===1||power(w,27,p)===1))w++;
 assert(w<p,'exact primitive order 189');
 const y=powerBig(BigInt(w),P**BigInt(t-1),M);
 assert(powerBig(y,189n,M)===1n,'exact Teichmuller root');
 let z=1n,out=1n;
 for(let k=1;k<=189;k++){
  z=z*y%M;if(gcd(189,k)!==1)continue;
  let v=0n;for(let i=A.length-1;i>=0;i--)v=(v*z+A[i])%M;
  out=out*v%M;
 }
 return out;
};
const resPrime=(a,b,p)=>{
 a=trim(a.slice());b=trim(b.slice());let v=1;
 while(b.length>1){
  const e=a.length-1,f=b.length-1,lead=b.at(-1),q=power(lead,p-2,p);
  if(e*f%2)v=mod(-v,p);
  for(let j=e-f;j>=0;j--){const c=a[j+f]*q%p;if(c)for(let i=0;i<=f;i++)a[j+i]=mod(a[j+i]-c*b[i],p);}
  a=trim(a);if(!a.length)return 0;
  v=v*power(lead,e-a.length+1,p)%p;[a,b]=[b,a];
 }
 return b.length?v*power(b[0],a.length-1,p)%p:0;
};
const checkSmall=()=>{
 const C=prep(1701,189),C0=prep(189,189);let comparisons=0;
 for(const [c,p] of [[C0,379],[C,69931]]){
  const M=BigInt(p)**3n,A=foldedMod(c,M),v=norm189(A,M);
  assert(v===splitProduct(A,p,3)&&v%BigInt(p)===0n&&v%BigInt(p)**2n!==0n,'exact depth-one norm modulo p^3');
  comparisons++;console.log(JSON.stringify({p,n:c===C?1701:189,normalized:(v/BigInt(p)).toString()}));
 }
 const primes=[1721,1733,1741,1747,1753,1759,1777,69931],sv=sieve(69931);
 assert(primes.every(p=>sv[p]),'control primes');
 const M=product(primes.map(BigInt)),v=norm189(foldedMod(C,M),M);
 for(const p of primes){
  assert(v%BigInt(p)===BigInt(resPrime(phi[189].map(x=>mod(x,p)),poly(invTable(p,1701),1701,1,0,189,p),p)),'independent norm modulo p');
  comparisons++;
 }
 assert(JSON.stringify(scanNorm(C,primes,3).hit)==='[69931]'&&JSON.stringify(scanCRT(C,primes,3).hit)==='[69931]','same marked prime by both batch methods');
 const stats={splits:0};
 assert(possible([1n,0n,1n],[1n,5n],35n,stats)===1n&&stats.splits===1,'nonunit pivot is not a support certificate');
 console.log(JSON.stringify({comparisons,safeNonunitPivot:true}));
};

checkSmall();
const run=(lo,hi,engine)=>{
 const n=1750329,C=prep(n,189),p=7001317n;
 assert(norm189(foldedMod(C,p),p)===5017514n,'known 181 prime is not a conductor 189 station');
 let count=0,marks=[];
 for(let F=lo;F<=hi;F+=2500000){
  const T=Math.min(hi,F+2499999),ps=nicePrimes(F,T);
  const z=engine(C,ps,engine===scanNorm?128:48);
  count+=z.count;marks=marks.concat(z.hit);
  console.log(JSON.stringify({lo:F,hi:T,...z}));
 }
 return {lo,hi,count,marks};
};
if(typeof process!=="undefined"){
 if(process.argv.includes("--wide")){
  const z=run(5000001,17500000,scanNorm);
  assert(z.count===64394&&z.marks.length===0,'17.5-million hard-degree checkpoint');
  console.log(JSON.stringify(z));
 }
 if(process.argv.includes("--range")){
  const i=process.argv.indexOf("--range"),lo=Number(process.argv[i+1]),hi=Number(process.argv[i+2]);
  assert(Number.isSafeInteger(lo)&&Number.isSafeInteger(hi)&&lo>1750329&&lo<=hi&&hi<=90000000,'range');
  console.log(JSON.stringify(run(lo,hi,process.argv.includes("--crt")?scanCRT:scanNorm)));
 }
}
