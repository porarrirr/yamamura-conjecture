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
function pvnorm(P,p){
 const m=P.length,M=p*p,A=Array.from({length:m},(_,i)=>Array.from({length:m},(_,j)=>P[mod(i-j,m)]));
 let j=0,unit=1;
 function elim(from,M){for(j=from;j<m;j++){
  let i=j,k=j;
  outer:for(i=j;i<m;i++)for(k=j;k<m;k++)if(A[i][k]%p)break outer;
  if(i===m)break;
  if(i!==j){[A[i],A[j]]=[A[j],A[i]];unit=-unit;}
  if(k!==j){for(const row of A)[row[k],row[j]]=[row[j],row[k]];unit=-unit;}
  const B=A[j][j],v=inv(B,M);unit=mod(unit*B,p);
  for(let i=j+1;i<m;i++){const c=mod(A[i][j]*v,M);if(!c)continue;for(let k=j+1;k<m;k++)A[i][k]=mod(A[i][k]-c*A[j][k],M);A[i][j]=0;}
 }}
 elim(0,M);const t=m-j;
 for(let i=j;i<m;i++)for(let k=j;k<m;k++){ok(A[i][k]%p===0,"p-divisibility");A[i][k]/=p;}
 elim(j,p);return {t,unit:j===m?unit:0};
}
function row(m,p){
 let h=0,j0=1;while(j0*p<=m){h++;j0*=p;}
 const P=Array.from({length:m},(_,i)=>{let j=i||m,k=j0;while(j%p===0){j/=p;k/=p;}return mod(k*inv(j,p*p),p*p);}), X=Array(m+1).fill(0);X[0]=p-1;X[m]=1;
 const J=rgcd(X,trim(P.map(x=>x%p)),p),t=J.length-1;if(!t)return;
 const u=evalp(P,1,p*p);const v=u%p===0?1:0;
 const split=Array.from({length:p-1},(_,i)=>i+1).filter(a=>pow(a,m,p)===1&&evalp(P,a,p)===0).length;
 const N=pvnorm(P,p);ok(N.t===t,"defect");
 if(!u||!N.unit)return {p,m,h,t,v,split,deep:true};
 const z=mod(m*N.unit*inv(v?u/p:u,p),p);
 return {p,m,h,t,v,split,u,D:N.unit,z,ch:pow(z,(p-1)/2,p),sq:((t-v)%2!==0||pow(z,(p-1)/2,p)===p-1)};
}
function scan(){
 let cases=0;const hits=[];
 for(let p=3;p<=1100;p+=2)if(prime(p))for(let x=3;x*x<=169;x+=2)if(x%p){
  cases++;const z=row(x*x,p);if(z)hits.push(z);
 }
 return {cases,hits};
}

function res(a,b,p){let z=1;while(b.length>1){const m=a.length-1,n=b.length-1,c=rem(a,b,p);if(!c.length)return 0;
 if(m*n%2)z=-z;z=mod(z*pow(b[n],m-c.length+1,p),p);[a,b]=[b,c];}
 return b.length?mod(z*pow(b[0],a.length-1,p),p):0;}
function independent(p,m){
 let w=1;while(w*p<=m)w*=p;const M=p*p;
 const H=[0];for(let j=1;j<=m;j++){let k=j,f=w;while(k%p===0){k/=p;f/=p;}H[j]=mod(f*inv(k,M),M);}
 const roots=[];for(let a=1;a<p;a++)if(pow(a,m,p)===1&&evalp(H,a,p)===0)roots.push(a);
 ok(roots.length===1,"selected unique zero");const a=roots[0],l=mod(a-p*mod(((pow(a,m,M)-1)/p)*inv(m*pow(a,m-1,p),p),p),M);
 ok(pow(l,m,M)===1,"stem Hensel lift");const u=evalp(H,l,M);ok(u&&u%p===0,"shallow lift");
 const Q=Array.from({length:m},(_,i)=>pow(a,m-1-i,p));
 const D=mod(u/p*res(Q,trim(H.map(x=>x%p)),p),p);
 return [p,m,a,mod(l,M),u,D];
}
const ans=scan();ans.independent=[[37,9],[109,25],[313,169],[757,49],[11,25],[3,169]].map(([p,m])=>independent(p,m));
for(const [p,m,a,l,u,D] of ans.independent)ok(ans.hits.some(x=>x.p===p&&x.m===m&&x.D===D),"independent check");
ok(ans.cases===1092&&ans.hits.length===14,"scope count");
console.log(JSON.stringify(ans,null,2));
