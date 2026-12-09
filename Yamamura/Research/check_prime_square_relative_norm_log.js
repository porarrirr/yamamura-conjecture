"use strict";
function ok(b,m){if(!b)throw Error(m)}
const mod=(x,M)=>(x%M+M)%M;
function inv(a,M){let x=1n,y=0n,b=M;a=mod(a,M);while(b){const k=a/b;[a,b]=[b,a-k*b];[x,y]=[y,x-k*y];}ok(a===1n,"unit");return mod(x,M);}
function pow(a,e,M){let z=1n;while(e){if(e%2)z=z*a%M;a=a*a%M;e=Math.floor(e/2);}return z;}
function cycloDet(A,q,a,M){
 const s=a===1?1:q,d=(q-1)*s, N=q*s, v=Array(N).fill(0n);
 for(let j=0;j<A.length;j++)v[j%N]=mod(v[j%N]+A[j],M);
 for(let j=N-1;j>=d;j--)if(v[j])for(let i=0;i<q-1;i++)v[j-d+i*s]=mod(v[j-d+i*s]-v[j],M);
 const x=v.slice(0,d), C=Array.from({length:d},()=>Array(d).fill(0n));
 for(let j=0;j<d;j++){
  for(let i=0;i<d;i++)C[i][j]=x[i];
  const t=x.pop();x.unshift(0n);if(t)for(let i=0;i<q-1;i++)x[i*s]=mod(x[i*s]-t,M);
 }
 let D=1n;for(let k=0;k<d;k++){
  const pivot=C[k][k],z=inv(pivot,M);D=D*pivot%M;
  for(let i=k+1;i<d;i++)if(C[i][k]){const c=C[i][k]*z%M;
   for(let j=k+1;j<d;j++)if(C[k][j])C[i][j]=mod(C[i][j]-c*C[k][j],M);
  }
 }
 return D;
}
function tracePower(q,j,M){
 const L=Array.from({length:q},(_,i)=>i===0?0n:inv(BigInt(i),M));
 let z=Array(q).fill(0n);z[0]=1n;for(let t=0;t<j;t++){
  const y=Array(q).fill(0n);for(let a=0;a<q;a++)for(let b=0;b<q;b++)y[(a+b)%q]+=z[a]*L[b];
  z=y.map(x=>x%M);
 }
 return mod(BigInt(q)*z[0]-z.reduce((a,b)=>a+b,0n),M);
}
function one(q){
 const p=BigInt(q), M=p**7n, Q=p*p,B=Array(q*q).fill(0n);
 B[0]=Q+1n;
 for(let k=1;k<q*q;k++)B[k]=k%q?Q*inv(BigInt(k),M)%M:p*inv(BigInt(k/q),M)%M;
 const H=Array.from({length:q-1},(_,i)=>inv(BigInt(i+1),M)).reduce((a,b)=>a+b,0n)%M;
 ok(H%Q===0n,"Wolstenholme");
 const A=1n+Q+p*H, T3=tracePower(q,3,M),T4=tracePower(q,4,M);
 const U=cycloDet(B,q,1,M),V=cycloDet(B,q,2,M);
 const C=Array(q).fill(0n);C[0]=1n+Q;for(let j=1;j<q;j++)C[j]=p*inv(BigInt(j),M)%M;
 const D=cycloDet(C,q,1,M);
 const R=mod(V*inv(pow(U,q,M),M),M), E=mod(1n-2n*p**3n*H+p**4n*T3*inv(3n,M)-p**5n*T4*inv(4n,M),M);
 ok(R===E,"depth seven");
 ok(V===pow(D,q,M),"relative fibre depth seven");
 ok(U%p**6n===pow(A,q-1,p**6n),"lower depth six");
 ok(R%p**6n===mod(1n-2n*p**3n*H,p**6n),"Wolstenholme defect");
 return [q,Number(H/Q%p),Number((R-1n)/p**5n%Q),Number((R-E)%M)];
}
function harmonicControl(q){for(let d=2;d*d<=q;d++)ok(q%d!==0,"prime control");const p=BigInt(q),M=p**3n;let H=0n;for(let a=1;a<q;a++)H=(H+inv(BigInt(a),M))%M;return Number(H);}
const W=harmonicControl(16843);ok(W===0,"Wolstenholme example");
console.log(JSON.stringify({determinants:[7,11,13,17,19].map(one),harmonic16843:W}));
