"use strict";
const mod=(a,p)=>(a%p+p)%p;
const ok=(c,m)=>{if(!c)throw Error(m)};
function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true;}
function inv(a,M){let x=1,y=0,b=M;a=mod(a,M);while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}ok(a===1,"unit");return mod(x,M);}
function pow(x,k,p){let y=1;while(k){if(k%2)y=y*x%p;x=x*x%p;k=Math.floor(k/2);}return y}
function trim(a){while(a.length&&!a.at(-1))a.pop();return a;}
function rem(a,b,p){a=a.slice();const f=inv(b.at(-1),p);for(let i=a.length-b.length;i>=0;i--){const v=mod(a[i+b.length-1]*f,p);for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-v*b[j],p);}return trim(a);}
function rgcd(a,b,p){while(b.length){[a,b]=[b,rem(a,b,p)]}return a;}
const evalp=(a,x,p)=>a.reduceRight((v,c)=>mod(v*x+c,p),0);

function pg(p,m,h,r){
 const M=p**3,P=Array(m).fill(0), pp=p**h;
 for(let j=1;j<=m;j++){let k=j,c=pp;while(k%p===0){k/=p;c/=p;}P[j%m]=mod(c*inv(k,M),M);}
 if(h===0){
  const u=inv(p,m),L=Array(m).fill(0);for(let j=1;j<p;j++)L[j*u%m]=mod(L[j*u%m]+pow(inv(j,p),2,p),p);
  for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(L[j])P[(i+j)%m]=mod(P[(i+j)%m]-p*p*mod(i*L[j],p),M);
  if(r===2)P[0]=mod(P[0]+p*p,M);
 }
 return P;
}
function direct(p,m,h,r){const M=p**3,P=Array(m).fill(0),Q=p**(r+h),n=m*p**r,u=inv(pow(p,r,m),m);P[0]=Q%M;
 for(let i=1;i<=n;i++){let k=i,v=Q;while(k%p===0){k/=p;v/=p;}if(v%M===0)continue;const j=i*u%m;P[j]=mod(P[j]+mod(v,M)*inv(k,M),M);}
 return P;
}
const mulM=(a,b,M)=>Math.abs(a)*Math.abs(b)<2**52?mod(a*b,M):mod(Number(BigInt(a)*BigInt(b)%BigInt(M)),M);
function smith(A,p){
 const M=p**3,m=A.length,C=Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>A[mod(i-j,m)]));let u=1,k=0;const t=[];
 for(let j=0;j<=2;j++){
  const Q=p**(3-j);
  for(;k<m;k++){
   let a=k,b=k;
   outer:for(a=k;a<m;a++)for(b=k;b<m;b++)if(C[a][b]%p)break outer;
   if(a===m)break;
   if(a!==k){[C[a],C[k]]=[C[k],C[a]];u=-u;}if(b!==k){for(const row of C)[row[b],row[k]]=[row[k],row[b]];u=-u;}
   const B=C[k][k],v=inv(B,Q);u=mod(u*B,p);
   for(let a=k+1;a<m;a++){const c=mulM(C[a][k],v,Q);if(c)for(let b=k+1;b<m;b++)C[a][b]=mod(C[a][b]-mulM(c,C[k][b],Q),Q);C[a][k]=0;}
  }
  t.push(m-k);
  for(let a=k;a<m;a++)for(let b=k;b<m;b++){ok(C[a][b]%p===0,"smith");C[a][b]/=p;}
 }
 const a=mod(A.reduce((z,v)=>z+v,0),M);let v=0;
 if(a===0)v=3;else{let d=a;while(d%p===0){d/=p;v++;}}
 return {t,v,a,D:u,unit:v<3&&t[2]===0?mod(m*u*inv(a/p**v,p),p):0};
}
function tests(){
 let checks=0;
 for(const p of [5,7,11,13,17,19])for(const m of [3,7,9,11,15,25,27,49,81,121])if(m%p)for(const r of [2,3]){
  let h=0;while(p**(h+1)<=m)h++;
  const A=pg(p,m,h,r),B=direct(p,m,h,r);
  ok(A.every((x,i)=>x===B[i]),"direct scalar coefficients "+[p,m,h,r]);
  checks+=m;
 }
 const controls=[[5,121,2],[109,25,0],[37,9,0],[313,169,0],[757,49,0],[11,25,1],[5,9,1],[3,169,4]].map(([p,m,h])=>[p,m,h,smith(pg(p,m,h,4),p)]);
 return {checks,controls};
}

function identityOrder(p,m,r,j){
 const M=p**3,E=(p-1)*p**(j-1),S=p**(j-1),N=p*S,Q=p**r,x=Array(N).fill(0);x[0]=Q;
 for(let k=1;k<=m*Q;k++){let a=k,b=Q;while(a%p===0){a/=p;b/=p;}x[k%N]=mod(x[k%N]+b*inv(a,M),M);}
 for(let k=N-1;k>=E;k--)if(x[k])for(let i=0;i<p-1;i++)x[k-E+i*S]=mod(x[k-E+i*S]-x[k],M);
 // Horner in X=1+pi with integer coefficients modulo p³.
 const A=Array(E).fill(0);
 for(let j=E-1;j>=0;j--){for(let i=E-j-1;i>=1;i--)A[i]=mod(A[i]+A[i-1],M);A[0]=mod(A[0]+x[j],M);}
 let best=Infinity,index=-1;
 for(let i=0;i<E;i++)if(A[i]){let v=0,t=A[i];while(t%p===0){t/=p;v++;}const w=v*E+i;if(w<best){best=w;index=i;}}
 return [p,m,r,j,best,index,E];
}
const ans=tests();ans.shells=[[11,7,3],[43,29,2]].flatMap(([p,m,r])=>[1,r].map(j=>identityOrder(p,m,r,j)));
ok(ans.controls[0][3].v===2&&ans.controls[0][3].t.join()==="1,1,0"&&ans.controls[0][3].unit===1,"depth-two identity control");
for(const [p,m,r,j,w,i,E] of ans.shells)ok(j===r?w===p**r&&i===p**(r-1):w===2*E&&i===0,"wild identity shell");
console.log(JSON.stringify(ans,null,2));
