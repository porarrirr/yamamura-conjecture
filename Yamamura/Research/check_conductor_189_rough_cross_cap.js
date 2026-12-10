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
const bl=x=>{if(!x)return 0;const s=abs(x).toString(16);return (s.length-1)*4+Math.ceil(Math.log2(parseInt(s[0],16)+1));};
const eye=[1n,0n,0n,1n];
const mm=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h];
const ordered=(a,b,M)=>{
 if(a<0n){a=-a;M=[-M[0],-M[1],M[2],M[3]];}
 if(b<0n){b=-b;M=[M[0],M[1],-M[2],-M[3]];}
 if(a<b){[a,b]=[b,a];M=[M[2],M[3],M[0],M[1]];}
 return [a,b,M];
};
const apply=(M,a,b)=>ordered(M[0]*a+M[1]*b,M[2]*a+M[3]*b,M);
const advance=(a,b,M)=>{
 const q=a/b;return [b,a-q*b,[M[2],M[3],M[0]-q*M[2],M[1]-q*M[3]]];
};
const half=(a,b)=>{
 const n=bl(a),m=n>>1,stop=1n<<BigInt(m);
 if(b<stop)return eye;
 let c=a,d=b,M=eye;
 if(n>768){
  const k=BigInt(m),A=half(a>>k,b>>k);
  const [x,y,T]=apply(A,a,b);
  if(x<a&&y<b){c=x;d=y;M=T;}
  if(d<stop)return M;
  [c,d,M]=advance(c,d,M);
  if(d<stop)return M;
  const s=bl(c),r=BigInt(Math.max(0,2*m-s));
  const ch=c>>r,dh=d>>r;
  if(bl(ch)<n){
   const B=half(ch,dh),[x,y,T]=apply(B,c,d);
   if(x<c&&y<d){c=x;d=y;M=mm(T,M);}
  }
 }
 while(d>=stop)[c,d,M]=advance(c,d,M);
 return M;
};
const gcdHalf=(x,y)=>{
 let a=abs(x),b=abs(y);if(a<b)[a,b]=[b,a];
 while(b&&bl(a)>1200){
  const M=half(a,b),[x,y]=apply(M,a,b);
  if(x<a&&y<b){a=x;b=y;}else [a,b]=[b,a%b];
 }
 return gcd0(a,b);
};
const exactMul=(a,b)=>{
 if(!a.length||!b.length)return [];
 const size=v=>Math.max(...v.map(x=>abs(x).toString(16).length))*4;
 const w=BigInt(size(a)+size(b)+Math.ceil(Math.log2(Math.min(a.length,b.length)))+2);
 const base=1n<<w,mask=base-1n,half=base>>1n;
 const B=Math.max(1,Math.min(Math.max(a.length,b.length),Math.floor(100000000/Number(w))));
 const pack=a=>{let z=0n;for(let j=a.length-1;j>=0;j--)z=(z<<w)+a[j];return z;};
 const blocks=a=>Array.from({length:Math.ceil(a.length/B)},(_,j)=>[pack(a.slice(j*B,(j+1)*B)),Math.min(B,a.length-j*B)]);
 const A=blocks(a),C=a===b?A:blocks(b),v=Array(a.length+b.length-1).fill(0n);
 for(let i=0;i<A.length;i++)for(let j=a===b?i:0;j<C.length;j++){
  let z=A[i][0]*C[j][0],factor=a===b&&i!==j?2n:1n,len=A[i][1]+C[j][1]-1;
  for(let t=0;t<len;t++){let d=z&mask;if(d>=half)d-=base;v[(i+j)*B+t]+=factor*d;z=(z-d)>>w;}
  check(z===0n,'signed block has no carry');
 }
 return v;
};
const exactCubic=(A,d)=>{
 const eq=cyclo(d),m=eq.length-1;
 const red=a=>trim(reducePoly(a,eq)[0]),mul=(x,y)=>red(exactMul(x,y));
 const Z=[[],[],[]];A.forEach((x,i)=>Z[i%3].push(x));
 const [a,b,c]=Z.map(red),cube=x=>mul(mul(x,x),x);
 const r=[cube(a),red([0n,...cube(b)]),red([0n,0n,...cube(c)]),red([0n,...mul(mul(a,b),c)])];
 return trim(Array.from({length:m},(_,i)=>(r[0][i]??0n)+(r[1][i]??0n)+(r[2][i]??0n)-3n*(r[3][i]??0n)));
};
const down21=(A,report=()=>{})=>{
 const W=[Array(7).fill(0n),Array(7).fill(0n)];
 for(let i=0;i<A.length;i++){
  const a=i%3,b=5*i%7;if(a===2){W[0][b]-=A[i];W[1][b]-=A[i];}else W[a][b]+=A[i];
 }
 const r7=x=>trim(reducePoly(x,cyclo(7))[0]);
 const [a,b]=W.map(r7),ab=exactMul(a,b),aa=exactMul(a,a),bb=exactMul(b,b),v=r7(Array.from({length:Math.max(aa.length,ab.length,bb.length)},(_,i)=>(aa[i]??0n)-(ab[i]??0n)+(bb[i]??0n)));
 report('K7',v);
 const poly=[-1n,-2n,1n,1n],red=x=>trim(reducePoly(x,poly)[0]);
 let x=[1n],y=[],u=[0n,0n,0n],w=[0n,0n,0n];
 for(let i=0;i<v.length;i++){
  for(let j=0;j<3;j++){u[j]+=v[i]*(x[j]??0n);w[j]+=v[i]*(y[j]??0n);}
  const z=Array.from({length:Math.max(x.length,y.length+1)},(_,j)=>(x[j]??0n)+(y[j-1]??0n));
  [x,y]=[y.map(a=>-a),red(z)];
 }
 const uu=exactMul(u,u),uw=[0n,...exactMul(u,w)],ww=exactMul(w,w);
 const T=red(Array.from({length:Math.max(uu.length,uw.length,ww.length)},(_,i)=>(uu[i]??0n)+(uw[i]??0n)+(ww[i]??0n)));
 report('real7',T);
 const M=Array.from({length:3},()=>Array(3).fill(0n));
 let c=T;
 for(let i=0;i<3;i++){for(let j=0;j<3;j++)M[j][i]=c[j]??0n;c=red([0n,...c]);}
 return bareiss(M);
};
const fullNormExact=(A,report=()=>{})=>{
 const B=exactCubic(A,63);report('K63',B);
 const C=exactCubic(B,21);report('K21',C);
 return down21(C,report);
};
const norm7exact=(A)=>{
 const v=trim(reducePoly(A,cyclo(7))[0]);
 const poly=[-1n,-2n,1n,1n],red=x=>trim(reducePoly(x,poly)[0]);
 let x=[1n],y=[],u=[0n,0n,0n],w=[0n,0n,0n];
 for(let i=0;i<v.length;i++){
  for(let j=0;j<3;j++){u[j]+=v[i]*(x[j]??0n);w[j]+=v[i]*(y[j]??0n);}
  const z=Array.from({length:Math.max(x.length,y.length+1)},(_,j)=>(x[j]??0n)+(y[j-1]??0n));
  [x,y]=[y.map(a=>-a),red(z)];
 }
 const uu=exactMul(u,u),uw=[0n,...exactMul(u,w)],ww=exactMul(w,w);
 const T=red(Array.from({length:Math.max(uu.length,uw.length,ww.length)},(_,i)=>(uu[i]??0n)+(uw[i]??0n)+(ww[i]??0n)));
 
 const M=Array.from({length:3},()=>Array(3).fill(0n));
 let c=T;
 for(let i=0;i<3;i++){for(let j=0;j<3;j++)M[j][i]=c[j]??0n;c=red([0n,...c]);}
 return bareiss(M);
};

const bits=x=>{const h=abs(x).toString(16);return h==='0'?0:(h.length-1)*4+Math.ceil(Math.log2(parseInt(h[0],16)+1));};
const roughFast=(R,D)=>{
 let m=abs(R),s=0;while(m>1n){const g=gcdHalf(m,D);if(g===1n)break;m/=g;s++;}
 return [m,s];
};
const exactTarget=out=>{
 const t=Date.now(),n=1750329,{A,D}=cleared(n);
 out({stage:'cleared',bits:bits(D),ms:Date.now()-t});
 const R=fullNormExact(A,(name,v)=>out({stage:name,bits:v.reduce((p,x)=>Math.max(p,bits(x)),0),ms:Date.now()-t}));
 out({stage:'exact R189',bits:bits(R),ms:Date.now()-t});
 for(const d of [3,7]){
  const x=additiveFold(A,d);let v;
  if(d===3)v=norm3(A);
  else if(d===7)v=norm7exact(x);
  else {const [a,b]=exactCubic(x,3);v=(a??0n)**2n-(a??0n)*(b??0n)+(b??0n)**2n;}
  const [m,s]=roughFast(v,D);
  out({stage:'other rough norm',d,bits:bits(m),strips:s,ms:Date.now()-t});
  const q=gcdHalf(m,R%m);
  check(q===1n&&(d!==7||bits(m)===15149763),'actual exact cross-cap checkpoint');
  out({stage:'common rough cap',d,bits:bits(q),q:String(q),ms:Date.now()-t});
 }
};
const confirmAlternate=()=>{
 for(const n of [189,1701]){
  const {A}=cleared(n),P=fullNormExact(A);
  check(P===normThreeSeven(189,A),'exact independent full norm');
  for(const q of [199n,211n,223n,69931n])check(md(P,q)===norm189Reduced(A.map(x=>md(x,q)),q),'exact-to-modular norm');
  check(norm7exact(additiveFold(A,7))===normInteger(n,7,A),'two exact R7 norms');
 }
 for(let j=1;j<=70;j++){
  const a=5n**BigInt(347+j)+BigInt(j*j),b=7n**BigInt(307+j)+BigInt(j*j*j);
  check(gcdHalf(a,b)===lgcd(a,b),'recursive gcd checks');
 }
};
confirmAlternate();
if(typeof process!=='undefined'&&process.argv.includes('--exact-target')){
 exactTarget(z=>console.log(JSON.stringify(z)));
}


const primePool=(L,U)=>{
 const a=new Uint8Array(U-L+1);a.fill(1);
 for(const p of primes(Math.floor(Math.sqrt(U)))){
  let v=Math.max(p*p,Math.ceil(L/p)*p);for(;v<=U;v+=p)a[v-L]=0;
 }
 const out=[];for(const r of [1,4,16])for(let p=L+(r-L%63+63)%63;p<=U;p+=63)if(p>1&&a[p-L])out.push(BigInt(p));
 return out;
};
const markedPoolGcd=(R,L,U,block=2000000)=>{
 const rows=[];
 for(let lo=L;lo<=U;lo+=block){
  const hi=Math.min(U,lo+block-1),P=primePool(lo,hi);
  if(P.length)rows.push({lo,hi,M:prod(P),count:P.length});
 }
 const M=prod(rows.map(x=>x.M)),G=gcdHalf(R,M),primes=[];
 if(G!==1n)for(const row of rows){
  const g=gcdHalf(G,row.M);
  if(g!==1n)for(const p of primePool(row.lo,row.hi))if(g%p===0n)primes.push(String(p));
 }
 return {L,U,count:rows.reduce((t,x)=>t+x.count,0),hits:primes,product:String(G)};
};

const poolControls=()=>{
 for(const [n,U,want] of [[189,10100,'379'],[1701,70000,'69931']]){
  const {A}=cleared(n),R=fullNormExact(A),z=markedPoolGcd(R,n+1,U,20000);
  check(z.hits.join(',')===want,'direct prime product vs known actual station');
  console.log(JSON.stringify({n,...z}));
 }
};

const stationAndMark=(A,p)=>{
 const a=A.map(x=>md(x,p)),Phi=cyclo(189).map(x=>md(x,p));
 const rem=(m,w)=>{
  const v=w.map(x=>md(x,p)),b=bipow(p,m.at(-1),p-2n);
  for(let i=v.length-m.length;i>=0;i--){
   const c=v[i+m.length-1]*b%p;
   if(c)for(let j=0;j<m.length;j++)v[i+j]=md(v[i+j]-c*m[j],p);
  }
  return trim(v.slice(0,m.length-1));
 };
 let S=Phi;
 for(let u=rem(S,a);u.length;){const v=rem(u,S);S=u;u=v;}
 if(S.length<=1)return {degree:0,nonresidueFaces:0};
 const s=rem.bind(null,S);
 const mul=(a,b)=>s(exactMul(a,b));
 const pow=(a,e)=>{let v=[1n];while(e){if(e&1n)v=mul(v,a);a=mul(a,a);e>>=1n;}return v;};
 const J=[1,2,4,8,16,31,32,47,55,59,61,62];
 const E=Array(S.length-1).fill(0n);
 for(const j of J){const a=pow([0n,1n],3n*BigInt(j));for(let i=0;i<a.length;i++)E[i]=(E[i]+a[i])%p;}
 const E2=mul(E,E),L=E.slice(),u=(p+1n)/2n,K=E.map((a,i)=>md((a-(E2[i]??0n))*u,p));
 L[0]=(L[0]+1n)%p;K[0]=(K[0]+8n)%p;
 const W=pow(mul(L,K),(p-1n)/2n);
 const sign=(W[0]===1n&&W.slice(1).every(x=>x===0n))?1:(W[0]===p-1n&&W.slice(1).every(x=>x===0n))?-1:0;
 return {degree:S.length-1,markSign:sign,eta:E.map(String),shape:S.map(String)};
};

poolControls();
for(const [n,p,w] of [[189,379n,-1],[1701,69931n,-1]]){
 const z=stationAndMark(cleared(n).A,p);check(z.degree===1&&z.markSign===w,'exact known beta mark');
}

const localGeometricMasks=(n,p,k=3)=>{
 const P=BigInt(p);check(BigInt(n)<P&&BP_Local(P,BigInt(k),21n)===1n,'marked prime and splitting base');
 const L=Number(gcdbatch(BigInt(n),P**BigInt(k)-1n));
 check(L<=16384,'local mask currently bounded by base-root degree');
 const inv=new Uint32Array(n+1);inv[1]=1;
 for(let j=2;j<=n;j++)inv[j]=Number(P-BigInt(Math.floor(p/j))*BigInt(inv[p%j])%P);
 const x1=d=>{const v=Array(d+1).fill(0n);v[0]=P-1n;v[d]=1n;return v;};
 const prem=(m,v)=>{
  let a=v.map(x=>md(x,P)),b=invWithMod(m.at(-1),P);
  for(let i=a.length-m.length;i>=0;i--){
   const q=a[i+m.length-1]*b%P;
   if(q)for(let j=0;j<m.length;j++)a[i+j]=md(a[i+j]-q*m[j],P);
  }
  return trim(a.slice(0,m.length-1));
 };
 const pgcd=(u,v)=>{
  let a=trim(u.slice()),b=trim(v.slice());while(b.length)[a,b]=[b,prem(b,a)];
  const q=invWithMod(a.at(-1),P);return a.map(x=>q*x%P);
 };
 const pdiv=(u,v)=>{
  let [a,b]=reducePoly(u,v);check(a.every(x=>x%P===0n),'exact finite-field division');
  return trim(b.map(x=>md(x,P)));
 };
 const ps=d=>{const a=[];for(let q=2;q*q<=d;q++)if(d%q===0){a.push(q);while(d%q===0)d/=q;}if(d>1)a.push(d);return a;};
 const rows=[];
 let delta=0;
 const base=Array(L).fill(1n); // G_L=(Y^L-1)/(Y-1)
 for(const f of divisors(n/L)){
  if(f*(f+1)>n)continue;
  let g=base;
  for(let r=0;r<f&&g.length>1;r++){
   const b=Array(L).fill(0);
   if(!r)b[0]=1;
   for(let j=r||f,i=r?0:1;j<=n;j+=f,i++){const k=i%L;b[k]+=inv[j];if(b[k]>=p)b[k]-=p;}
   g=pgcd(g,b.map(BigInt));
  }
  if(g.length<=1)continue;
  for(const q of ps(f))g=pdiv(g,pgcd(g,x1(L/q)));
  if(g.length<=1)continue;
  delta+=(g.length-1)*f;
  rows.push({f,geometric:(g.length-1)*f,mask:g.map(String)});
 }
 return {p,n,L,delta,rows};
};
const BP_Local=(a,e,m)=>bipow(m,a,e);

for(const [n,p] of [[189,379],[1701,69931]]){
 const a=localGeometricMasks(n,p);check(a.delta===1,'independent full stationary mask at known mark');
}
if(typeof process!=='undefined'&&process.argv.includes('--exact-scan')){
 const i=process.argv.indexOf('--exact-scan'),L=Number(process.argv[i+1]),U=Number(process.argv[i+2]);
 check(Number.isSafeInteger(L)&&Number.isSafeInteger(U)&&L>1750329&&L<=U&&U<=1000000000,'above-degree prime-pool bounds');
 const t=Date.now(),{A}=cleared(1750329),R=fullNormExact(A);check(bits(R)===272696107,'large exact norm size');
 const z=markedPoolGcd(R,L,U,20000000);
 const hitDepth=z.hits.map(p=>{const P=BigInt(p);let v=R,t=0;while(v%P===0n){v/=P;t++;}const L=Number(gcdbatch(1750329n,P**3n-1n));return {p,v:t,mod189:Number(P%189n),...stationAndMark(A,P),complementMask:L<=16384?localGeometricMasks(1750329,Number(P)):{L,notRun:'large base-root degree'}};});
 console.log(JSON.stringify({...z,hitDepth,ms:Date.now()-t}));
}
