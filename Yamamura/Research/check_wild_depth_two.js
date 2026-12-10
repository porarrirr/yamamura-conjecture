'use strict';
const assert=(x,s)=>{if(!x)throw Error(s);};
const mod=(x,m)=>(x%m+m)%m;
const inv=(u,m)=>{
 let v=m,a=1n,b=0n;
 while(v){const t=u/v;[u,v]=[v,u-t*v];[a,b]=[b,a-t*b];}
 assert(u===1n,'unit inverse');return mod(a,m);
};
const vp=(x,p)=>{let t=0;if(x===0n)return Infinity;while(x%p===0n){x/=p;t++;}return t;};
const coeff=(k,p,e,M)=>{
 let u=BigInt(k),r=e;
 while(u%p===0n){u/=p;r--;}
 const q=p**BigInt(r);
 return q<M?q*inv(u,M/q):0n;
};
const gcd=(a,b,p)=>{
 const trim=x=>{while(x.length&&!x.at(-1))x.pop();return x;};
 a=trim(a);b=trim(b);
 while(b.length){
  const ia=inv(b.at(-1),p);
  for(let j=a.length-b.length;j>=0;j--){
   const f=mod(a[j+b.length-1]*ia,p);
   for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-f*b[i],p);
  }
  [a,b]=[b,trim(a)];
 }
 return a;
};
const choose=(n,k)=>{let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);return z;};
let bounds=0,compare=0,top=0;
const test=(P,N,a,edge=false)=>{
 const p=BigInt(P),d=P**a,n=N*d;
 let h=0;while(P**(h+1)<=N)h++;
 const e=h+a,J=p**BigInt(h+3),V=p**BigInt(e);
 const A=Array(N).fill(0n),B=A.slice(),C=A.slice();A[0]=V;B[0]=V;
 for(let k=1;k<=n;k++)A[k%N]=mod(A[k%N]+coeff(k,p,e,J),J);
 for(let k=1;k<=N;k++){const j=k*d%N;B[j]=mod(B[j]+coeff(k,p,h,J),J);}
 for(let r=1;r<P;r++){
  const j=(r*d/P)%N,C0=inv(BigInt(r)**2n,p);
  C[j]=mod(C[j]+BigInt(N)*p**BigInt(h+2)*C0,J);
 }
 let D=A.map((x,i)=>mod(x-B[i],J));
 D=D.map((x,i)=>mod(x-D[mod(BigInt(i-d),BigInt(N))]-C[i],J));
 assert(D.every(x=>x===D[0]),'tame correction '+[P,N,a]);compare++;
 const sum=x=>x.reduce((t,z)=>t+z,0n);
 const I=mod(sum(A),J);
 const extra=P===3?2n:0n;
 assert(I===mod(sum(B)+p**BigInt(h+2)*extra,J),'identity correction');compare++;
 if(edge) {
  const k=Math.floor(Math.log2(n)),u=2**k;
  assert(3*u<2*n&&4*n<7*u,'strict Q3 control');
  assert(vp(I,p)===h+2,'exact edge identity depth');
  assert(gcd(Array(N).fill(1n),A.map(x=>mod(x,p)),p).length===1,'all nonidentity tame units');
  assert(mod(-BigInt(N),p)===4n,'discriminant prefactor square');
 }
 for(let b=1;b<=a;b++){
  if(N===1)continue;
  const L=P**b,Q=L/P,deg=L-Q,S=e+a-2*b+2,W=p**BigInt(S),M=W*p;
  const tab=Array.from({length:N},()=>Array(deg).fill(0n));
  const put=(x,y,c)=>{
   if(y<deg)tab[x][y]+=c;
   else for(let j=0;j<P-1;j++)tab[x][y%Q+j*Q]-=c;
  };
  for(let k=1;k<=n;k++){
   const y=k%L;if(y===0)continue;
   const c=coeff(k,p,e,M);if(c){put(k%N,y,c);put(k%N,0,-c);}
  }
  for(let x=0;x<N-1;x++){
   let t=0n;
   for(let y=0;y<deg;y++){
    const z=mod(tab[x][y]-tab[N-1][y],M);
    assert(z%W===0n,'nonidentity integral wild depth '+[P,N,a,b,x,y]);
    t+=z/W;
   }
   assert(t%p===0n,'strict wild margin');bounds++;
  }
 }
 // At pure top level, only the last two shells survive modulo p^(h+2).
 // Their wild variable is U=Y^(p^(a-1)), with primitive order p.
 if(vp(I,p)>=h+2) {
  const M=p**BigInt(h+2), folded=Array(P).fill(0n);
  for(let k=1;k<=n;k++){
   const c=coeff(k,p,e,M);if(!c)continue;
   assert(k%(d/P)===0,'top shell exponents');
   const j=(k/(d/P))%P;folded[j]=mod(folded[j]+c,M);
  }
  const base=p**BigInt(h+1);
  assert(folded.every(x=>x%base===0n),'top pure-wild coefficient scaling');
  // Set U=1+lambda, then subtract the only top coefficient times Phi_p(1+lambda).
  const out=Array(P).fill(0n);
  for(let k=0;k<P;k++)for(let j=0;j<=k;j++)out[j]+=folded[k]/base*choose(k,j);
  for(let j=0;j<P-1;j++)out[j]=mod(out[j]-out[P-1]*choose(P,j+1),p);
  assert(out[0]===0n&&out[1]===mod(-BigInt(N),p),'pure wild leading fractional term');
  top++;
 }
};
for(const [p,N,a] of [[3,1,2],[3,5,2],[3,7,3],[3,25,4],[5,9,2],[5,7,3],[7,9,2],[7,25,2],[11,25,2],[11,7,2]])test(p,N,a);
test(11,7,4,true);
assert(bounds>300&&compare===22&&top>=2,'coverage');
console.log(JSON.stringify({bounds,compare,top,strictQ3EdgeDegree:102487,prime:11}));
