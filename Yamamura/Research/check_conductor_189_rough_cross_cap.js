'use strict';
const check=(x,s)=>{if(!x)throw Error(s);};
const abs=x=>x<0n?-x:x;
const md=(x,m)=>(x%m+m)%m;
const gcd0=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
// Short unimodular exact blocks: approximate high bits only chooses a matrix.
// Correctness uses det=+-1 and exact nonnegative progress, not equality to Euclid.
const lgcd=(u,v)=>{
 let a=abs(u),b=abs(v);if(a<b)[a,b]=[b,a];if(!b)return a;
 let bits=a.toString(2).length;
 while(b){
  if(bits<=120)return gcd0(a,b);
  let sh=Math.max(0,bits-48);
  let A=Number(a>>BigInt(sh)),B=Number(b>>BigInt(sh));
  if(!A){bits=a.toString(2).length;continue;}
  if(A>=2**48){bits=a.toString(2).length;continue;}
  let c=1,d=0,e=0,f=1,steps=0;
  while(B){
   const q=Math.floor(A/B),g=c-q*e,h=d-q*f;
   if(Math.max(Math.abs(g),Math.abs(h))>=2**24)break;
   [c,d,e,f]=[e,f,g,h];[A,B]=[B,A-q*B];steps++;
   if(B<2**21)break;
  }
  if(steps>=2){
   let x=abs(BigInt(c)*a+BigInt(d)*b),y=abs(BigInt(e)*a+BigInt(f)*b);
   if(x<y)[x,y]=[y,x];
   if(x<a&&y<b){a=x;b=y;const h=a>>BigInt(sh);bits=h?h.toString(2).length+sh:a.toString(2).length;continue;}
  }
  [a,b]=[b,a%b];const h=a>>BigInt(sh);bits=h?h.toString(2).length+sh:a.toString(2).length;
 }
 return a;
};
const primes=n=>{const S=new Uint8Array(n+1);S.fill(1,2);for(let p=2;p*p<=n;p++)if(S[p])for(let j=p*p;j<=n;j+=p)S[j]=0;return Array.from(S,(s,i)=>s?i:0).filter(Boolean);};
const prod=L=>{let a=L;while(a.length>1){const x=[];for(let i=0;i<a.length;i+=2)x.push(a[i]*(a[i+1]??1n));a=x;}return a[0]??1n;};
const prep=(n,d)=>{
 const C=[];
 for(let r=1;r<=d;r++){
  const f=(l,h)=>{if(l>=h)return [0n,1n];if(h-l===1)return [1n,BigInt(r+d*l)];
   const m=(l+h)>>1,[a,b]=f(l,m),[x,y]=f(m,h);return [a*y+x*b,b*y];};
  C[r%d]=f(0,Math.floor((n-r)/d)+1);
 }
 return C;
};
const cleared=(n)=>{
 const Ps=primes(n),D=prod(Ps.map(p=>{let q=p;while(q*p<=n)q*=p;return BigInt(q);}));
 const A=prep(n,189).map(([a,b])=>{const g=lgcd(a,b),y=b/g;check(D%y===0n,'cleared denominator');return (D/y)*(a/g);});
 A[0]+=D;return {A,D,Ps};
};
const reduceRough=(R,D)=>{
 let C=abs(R),steps=0;
 while(C>1n){const g=lgcd(C,D);if(g===1n)break;C/=g;steps++;}
 return [C,steps];
};
const additiveFold=(A,m)=>{const v=Array(m).fill(0n);for(let i=0;i<A.length;i++)v[i%m]+=A[i];return v;};
const norm3=A=>{
 const [a,b,c]=additiveFold(A,3),x=a-c,y=b-c;
 return x*x-x*y+y*y;
};

const gcdbatch=(u,v)=>{
 let a=abs(u),b=abs(v);if(a<b)[a,b]=[b,a];if(!b)return a;
 let bits=a.toString(2).length;
 const threshold=1n<<300n;
 while(b&&bits>1000){
  const h=BigInt(bits-512);
  let x=a>>h,y=b>>h;
  let c=1n,d=0n,e=0n,f=1n,k=0;
  while(y>=threshold){
   const q=x/y;[x,y]=[y,x-q*y];[c,d,e,f]=[e,f,c-q*e,d-q*f];k++;
  }
  if(k>=2){
   let A=abs(c*a+d*b),B=abs(e*a+f*b);if(A<B)[A,B]=[B,A];
   if(A<a&&B<b){a=A;b=B;const h0=a>>h;bits=h0?Number(h)+h0.toString(2).length:a.toString(2).length;continue;}
  }
  [a,b]=[b,a%b];const h0=a>>h;bits=h0?Number(h)+h0.toString(2).length:a.toString(2).length;
 }
 return lgcd(a,b);
};
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const phi={63:Array(37).fill(0)};
[1,-1,0,1,-1,0,1,0,-1,1,0,-1,1].forEach((x,i)=>phi[63][3*i]=x);
const power=(a,e,m)=>{let z=1;while(e){if(e%2)z=z*a%m;a=a*a%m;e=Math.floor(e/2);}return z;};
const phi21=[1,-1,0,1,-1,0,1,0,-1,1,0,-1,1];
let packingBudget=100000000;
const modularRing=(d,eq,m)=>{
 const degree=eq.length-1,ts=eq.flatMap((x,i)=>x&&i<degree?[[i,BigInt(x)]]:[]);
 const red=a=>{
  a=a.slice();
  for(let j=a.length-1;j>=degree;j--)if(a[j]){
   for(const [i,v] of ts)a[j-degree+i]=md(a[j-degree+i]-v*a[j],m);
  }
  return trim(a.slice(0,degree));
 };
 const w=BigInt(2*m.toString(2).length+Math.ceil(Math.log2(degree))+1),mask=(1n<<w)-1n;
 const pack=v=>{let q=0n;for(let i=v.length-1;i>=0;i--)q=(q<<w)|v[i];return q;};
 const mul=(a,b)=>{
  if(!a.length||!b.length)return [];
  const B=Math.max(1,Math.min(degree,Math.floor(packingBudget/Number(w)))),z=Array(a.length+b.length-1).fill(0n);
  const blocks=a=>Array.from({length:Math.ceil(a.length/B)},(_,j)=>
    [pack(a.slice(j*B,(j+1)*B)),Math.min(B,a.length-j*B)]);
  const x=blocks(a),y=a===b?x:blocks(b);
  for(let i=0;i<x.length;i++)for(let j=a===b?i:0;j<y.length;j++){
   let v=x[i][0]*y[j][0];const factor=a===b&&i!==j?2n:1n,len=x[i][1]+y[j][1]-1;
   for(let t=0;t<len;t++){
    const k=(i+j)*B+t;z[k]=(z[k]+factor*(v&mask))%m;v>>=w;
   }
   check(v===0n,'exact packed product');
  }
  return red(z);
 };
 const shift=(v,k)=>red(Array(k).fill(0n).concat(v));
 const conj=(a,g)=>{
  const b=Array(d).fill(0n);for(let i=0;i<a.length;i++)b[i*g%d]=a[i];return red(b);
 };
 return {red,mul,shift,conj};
};
const norm189Reduced=(A,M)=>{
 const cubic=(v,d,eq)=>{
  const {red,mul,shift}=modularRing(d,eq,M),z=[[],[],[]];
  for(let i=0;i<v.length;i++)z[i%3].push(v[i]);
  const [a,b,c]=z.map(red),cube=x=>mul(mul(x,x),x);
  const terms=[cube(a),shift(cube(b),1),shift(cube(c),2),shift(mul(mul(a,b),c),1)];
  return trim(Array.from({length:eq.length-1},(_,i)=>md((terms[0][i]??0n)+(terms[1][i]??0n)+(terms[2][i]??0n)-3n*(terms[3][i]??0n),M)));
 };
 let v=cubic(cubic(A,63,phi[63]),21,phi21);
 const {mul,conj}=modularRing(21,phi21,M);
 for(const [g,s,r] of [[8,1,2],[10,3,2],[10,1,3]]){
  let q=v;for(let i=1;i<r;i++)q=mul(q,conj(v,power(g,s*i,21)));v=q;
 }
 check(v.length<=1,'relative norm lands in scalar');return v[0]??0n;
};

const bipow=(m,x,e)=>{let r=1n;while(e){if(e&1n)r=r*x%m;x=x*x%m;e>>=1n;}return r;};
const invWithMod=(a,m)=>{
 let b=m,u=1n,v=0n;
 while(b){const d=a/b;[a,b]=[b,a%b];[u,v]=[v,u-d*v];}
 check(a===1n,'unit during independent Euclidean check');return md(u,m);
};
const phi189=Array(109).fill(0n);
phi21.forEach((c,i)=>phi189[9*i]=BigInt(c));
const modularRes=(A,B,M)=>{
 let a=trim(A.map(z=>md(z,M))),b=trim(B.map(z=>md(z,M))),v=1n;
 while(b.length>1){
  const da=a.length-1,db=b.length-1,q=b.at(-1);
  const u=invWithMod(q,M);
  for(let j=da-db;j>=0;j--){
   const c=a[j+db]*u%M;
   if(c)for(let i=0;i<=db;i++)a[j+i]=md(a[j+i]-c*b[i],M);
  }
  a=trim(a);if(!a.length)return 0n;
  if(da*db%2)v=md(-v,M);
  v=v*bipow(M,q,BigInt(da-a.length+1))%M;
  [a,b]=[b,a];
 }
 return b.length?v*bipow(M,b[0],BigInt(a.length-1))%M:0n;
};
const mathCheck=()=>{
 let x=123n;
 for(let i=0;i<1000;i++){
  x=(x*13499984731n+39n)%2n**481n;const a=x+3n**BigInt(i%100),b=x*x%2n**519n;
  check(lgcd(a,b)===gcd0(a,b)&&gcdbatch(a,b)===gcd0(a,b),'independent gcd comparisons');
 }
 const cases=[];
 for(const n of [189,1701]){
  const {A,D}=cleared(n),[M,r]=reduceRough(norm3(A),D),B=A.map(x=>md(x,M));
  const support=norm189Reduced(B,M);
  packingBudget=5000;
  check(norm189Reduced(B,M)===support,'forced split equals full packing');
  packingBudget=100000000;
  check(lgcd(M,support)===1n,'actual rough cap');
  check(support===modularRes(phi189,B,M),'independent unit-pivot composite-modulus resultant');
  for(const p of [379n,69931n,74869n]){
   if(p<=BigInt(n))continue;
   const C=A.map(x=>md(x,p));
   check(norm189Reduced(C,p)===modularRes(phi189,C,p),'independent prime resultant');
  }
  cases.push({n,bits:M.toString(2).length,steps:r,g:'1'});
 }
 // Synthetic positive cross-cap. The two rational integer roots are primitive
 // residue roots of orders 3 and 189 at p=379. This is NOT F_n.
 const p=379n,z=304n,y=bipow(p,z,63n);
 check(bipow(p,z,189n)===1n&&bipow(p,z,63n)!==1n&&bipow(p,z,27n)!==1n&&y!==1n,'synthetic exact root orders');
 const A=Array(189).fill(0n);A[0]=z*y;A[1]=-(z+y);A[2]=1n;
 const {D}=cleared(189),[M]=reduceRough(norm3(A),D);
 const g=lgcd(M,norm189Reduced(A.map(x=>md(x,M)),M));
 check(g%p===0n,'synthetic nonempty rough cap');
 console.log(JSON.stringify({gcdControls:1000,cases,syntheticSharedPrime:String(p),syntheticCap:String(g)}));
};
const divisors=n=>{const out=[];for(let d=1;d*d<=n;d++)if(n%d===0){out.push(d);if(n!==d*d)out.push(n/d);}return out.sort((a,b)=>a-b);};
const cyMemo=[[0n],[ -1n, 1n ]];
const reducePoly=(u,b)=>{
 let a=u.slice(),v=Array(Math.max(0,a.length-b.length+1)).fill(0n);
 for(let j=v.length-1;j>=0;j--){
  const c=a[j+b.length-1];v[j]=c;
  if(c)for(let i=0;i<b.length;i++)a[j+i]-=c*b[i];
 }
 if(a.length>=b.length)a=a.slice(0,b.length-1);return [a,v];
};
const cyclo=d=>{
 if(cyMemo[d])return cyMemo[d];
 let a=Array(d+1).fill(0n);a[0]=-1n;a[d]=1n;
 for(const t of divisors(d).slice(0,-1)){
  const [r,q]=reducePoly(a,cyclo(t));check(r.every(x=>x===0n),'integer cyclotomic division');a=q;
 }
 return cyMemo[d]=a;
};
const bareiss=A=>{
 const a=A.map(v=>v.slice());let z=1n,sign=1n,d=a.length;
 for(let i=0;i<d-1;i++){
  let k=i;while(k<d&&!a[k][i])k++;if(k===d)return 0n;
  if(k!==i){[a[i],a[k]]=[a[k],a[i]];sign=-sign;}
  const c=a[i][i];
  for(let k=i+1;k<d;k++)for(let j=i+1;j<d;j++){
   const b=c*a[k][j]-a[k][i]*a[i][j];
   check(b%z===0n,'Bareiss exact pivot');a[k][j]=b/z;
  }
  for(let k=i+1;k<d;k++)a[k][i]=0n;
  z=c;
 }
 return sign*a[d-1][d-1];
};
const normInteger=(n,d,A)=>{
 check(189%d===0&&n%d===0,'representative folded period');
 const B=cyclo(d),k=B.length-1,Z=Array.from({length:k},()=>Array(k).fill(0n));
 let [v]=reducePoly(additiveFold(A,d),B);
 v=Array.from({length:k},(_,j)=>v[j]??0n);
 for(let i=0;i<k;i++){
  for(let j=0;j<k;j++)Z[j][i]=v[j];
  v=reducePoly([0n,...v],B)[0];
 }
 return bareiss(Z);
};
const smallCaps=(n,every)=>{
 const {A,D}=cleared(n),out=[];
 for(const d of divisors(n).filter(d=>d>1&&d<189&&189%d===0&&(every||d<=27))){
  const R=normInteger(n,d,A);if(d===3)check(R===norm3(A),'norm3 agrees with Bareiss');
  const [M]=reduceRough(R,D),u=M===1n?0n:norm189Reduced(A.map(x=>md(x,M)),M),g=lgcd(M,u);
  out.push({d,g:String(g),bits:M.toString(2).length});
 }
 return out;
};

const integerRing=(d,eq)=>{
 const degree=eq.length-1;
 const red=a=>trim(reducePoly(a,eq)[0]);
 const mul=(a,b)=>{
  if(!a.length||!b.length)return [];
  const z=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];
  return red(z);
 };
 const shift=(a,k)=>red(Array(k).fill(0n).concat(a));
 const conj=(a,g)=>{
  const z=Array(d).fill(0n);for(let i=0;i<a.length;i++)z[i*g%d]=a[i];return red(z);
 };
 return {degree,red,mul,shift,conj};
};
const normThreeSeven=(d,A,M=null)=>{
 const ring=(d)=>M===null?integerRing(d,cyclo(d)):modularRing(d,cyclo(d),M);
 const mod=M===null?(x=>x):(x=>md(x,M));
 while(d%9===0){
  d/=3;
  const {red,mul,shift}=ring(d),z=[[],[],[]];
  for(let j=0;j<A.length;j++)z[j%3].push(A[j]);
  const [a,b,c]=z.map(red),cube=x=>mul(mul(x,x),x);
  const terms=[cube(a),shift(cube(b),1),shift(cube(c),2),shift(mul(mul(a,b),c),1)];
  A=trim(Array.from({length:cyclo(d).length-1},(_,i)=>mod((terms[0][i]??0n)+(terms[1][i]??0n)+(terms[2][i]??0n)-3n*(terms[3][i]??0n))));
 }
 const {red,mul,conj}=ring(d);A=red(A);
 const chain=d===3?[[2,1,2]]:d===7?[[3,3,2],[3,1,3]]:d===21?[[8,1,2],[10,3,2],[10,1,3]]:null;
 check(chain,'only the degree-3/7/21 base field');
 for(const [g,s,r] of chain){let B=A;for(let i=1;i<r;i++)B=mul(B,conj(A,power(g,s*i,d)));A=B;}
 check(A.length<=1,'scalar norm');return A[0]??0n;
};
const complete1701=report=>{
 const n=1701,D=prod(primes(n).map(p=>{let q=p;while(q*p<=n)q*=p;return BigInt(q);}));
 const A=Array.from({length:n},(_,i)=>D/BigInt(i||n));A[0]+=D;
 const t=Date.now(),P=normThreeSeven(189,additiveFold(A,189)),[M,r]=reduceRough(P,D);
 report({stage:'full 189 rough',bits:M.toString(2).length,r,ms:Date.now()-t});
 for(const d of divisors(n).filter(d=>d>1&&d!==189)){
  const a=additiveFold(A,d).map(x=>md(x,M)),z=normThreeSeven(d,a,M),g=gcdbatch(M,z);
  report({d,bits:g.toString(2).length,g:String(g),ms:Date.now()-t});
 }
};

const target=n=>{
 const t=Date.now(),{A,D}=cleared(n);
 console.log(JSON.stringify({n,stage:'cleared',Dbits:D.toString(2).length,ms:Date.now()-t}));
 const R=norm3(A),[M,steps]=reduceRough(R,D);
 console.log(JSON.stringify({n,stage:'rough d=3',Rbits:R.toString(2).length,bits:M.toString(2).length,steps,ms:Date.now()-t}));
 if(n===1750329)check(D.toString(2).length===2524964&&R.toString(2).length===5049927&&M.toString(2).length===5049913,'actual large-input sizes');
 const b=M===1n?0n:norm189Reduced(A.map(x=>md(x,M)),M);
 console.log(JSON.stringify({n,stage:'189 norm mod rough',bits:b.toString(2).length,ms:Date.now()-t}));
 const g=gcdbatch(M,b);
 if(n===1750329)check(b.toString(2).length===5049912&&g===1n,'actual degree-1750329 cap');
 console.log(JSON.stringify({n,stage:'cross cap',bits:g.toString(2).length,g:String(g),ms:Date.now()-t}));
};
mathCheck();
const full189=smallCaps(189,true);
check(full189.length===6&&full189.every(z=>z.g==='1'),'all actual complementary conductors at n=189');
console.log(JSON.stringify({n:189,full189}));
if(typeof process!=='undefined'){
 if(process.argv.includes('--bench'))target(56700);
 if(process.argv.includes('--target'))target(1750329);
 if(process.argv.includes('--full-1701')){
  let k=0;complete1701(z=>{if(z.d){check(z.g==='1','all actual complementary caps at 1701');k++;}else check(z.bits===266791&&z.r===0,'rough R189 checkpoint');console.log(JSON.stringify(z));});
  check(k===10,'full complementary control count');
 }
}