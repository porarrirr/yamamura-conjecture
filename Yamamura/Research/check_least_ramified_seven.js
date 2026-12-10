'use strict';
const assert=(b,s)=>{if(!b)throw Error(s);};
const mod=(a,m)=>(a%m+m)%m;
const inv=(a,m)=>{for(let j=1;j<m;j++)if(mod(a*j,m)===1)return j;throw Error('nonunit inverse');};
const det=(A,m)=>{
 A=A.map(a=>a.slice());let z=1;
 for(let i=0;i<A.length;i++){
  let j=i;while(j<A.length&&(m===8?A[j][i]%2===0:A[j][i]===0))j++;
  assert(j<A.length,'invertible multiplication matrix');
  if(j!==i){[A[i],A[j]]=[A[j],A[i]];z=mod(-z,m);}
  const d=A[i][i],v=inv(d,m);z=mod(z*d,m);
  for(let k=i+1;k<A.length;k++){const c=mod(A[k][i]*v,m);if(c)for(let l=i;l<A.length;l++)A[k][l]=mod(A[k][l]-c*A[i][l],m);}
 }return z;
};
const N=1750329n;
const rows=[[2n,1048576n,15n]];
const multiplier=rows.reduce((v,row)=>v*row[2],1n);
assert(multiplier===15n,'grid size');
for(const [p,q,B] of rows){
 const lo=p===2n?3n*q/2n:p===5n?4n*q:q;
 const hi=p===2n?7n*q/4n:p===5n?5n*q:2n*q;
 assert(lo<N&&N<hi&&p*lo**B<N**B&&p*N**B<hi**B,'strict rational phase margins');
}
assert(N===3n**6n*7n**4n&&2n*7n**7n<N&&N<3n*7n**7n,'ramified second band');
const KNorm=(n,p,K)=>{
 const D=K.length-1;if(D===0)return 1;
 const step=v=>{const w=[0,...v];const c=w.pop();for(let i=0;i<D;i++)w[i]=mod(w[i]-c*K[i],p);return w;};
 const times=(a,b)=>{
  let z=Array(D).fill(0),v=a;
  for(const c of b){for(let i=0;i<D;i++)z[i]=mod(z[i]+c*v[i],p);v=step(v);}
  return z;
 };
 const one=[1,...Array(D-1).fill(0)],X=step(one),zero=Array(D).fill(0);
 const add=(a,b)=>a.map((x,i)=>mod(x+b[i],p));
 const rec=j=>{if(j===0n)return [one,zero];let [u,v]=rec(j>>1n);v=add(v,times(u,v));u=times(u,u);
   return j&1n?[times(u,X),add(v,u)]:[u,v];};
 let col=rec(n)[1],mat=Array.from({length:D},()=>Array(D));
 for(let j=0;j<D;j++){for(let i=0;i<D;i++)mat[i][j]=col[i];col=step(col);}
 return det(mat,p);
};
const buildK=(p,m)=>Array.from({length:m},(_,i)=>mod(m*inv(i+1,p),p));
assert(buildK(5,4).join(',')==='4,2,3,1','p=5 band polynomial');
assert(KNorm(N,3,buildK(3,1))===1&&KNorm(N,5,buildK(5,4))===1&&KNorm(N,7,buildK(7,2))===3,'exact odd leading norm representatives');

let stableFive=0,stableThree=0;
for(let s=1;s<=60;s+=2){
 const n=BigInt(s*s);
 if(s%5)for(let m=1;m<=4;m++){
  const u=KNorm(n,5,buildK(5,m));
  assert(u===1||u===4,'all p=5 bands on prime-to-five odd squares');stableFive++;
 }
 if(s%3)for(let m=1;m<=2;m++){
  assert(KNorm(n,3,buildK(3,m))===1,'all p=3 bands on prime-to-three odd squares');stableThree++;
 }
}
// Independently expand each actual coefficient modulo 8 and multiply directly in Z/8[X]/G_n.
const directDyadic=n=>{
 const k=Math.floor(Math.log2(n)),d=n-1,coeff=Array(d).fill(0);
 const put=(i,a)=>{if(i===n-1)for(let j=0;j<d;j++)coeff[j]=mod(coeff[j]-a,8);else coeff[i]=mod(coeff[i]+a,8);};
 for(let j=1;j<=n;j++){
  let u=j,e=k;while(u%2===0){u/=2;e--;}
  const b=2**e;if(b<8)put(j%n,mod(b*inv(u%8,8),8));
 }
 // Constant 2^k vanishes in all chosen controls.
 let col=coeff;const M=Array.from({length:d},()=>Array(d));
 for(let i=0;i<d;i++){
  for(let j=0;j<d;j++)M[j][i]=col[j];
  const last=col[d-1];col=[0,...col.slice(0,d-1)].map(x=>mod(x-last,8));
 }
 return det(M,8);
};
for(const n of [25,49,51,99]){
 const b=2**Math.floor(Math.log2(n));assert(6*b<4*n&&4*n<7*b,'strict Q3 control');
 assert(directDyadic(n)===1,'direct dyadic determinant');
}
const scan=(H)=>{
 let n=N,P=rows.map(x=>x[1]),q=7n**7n,count=0;
 for(let u=0;u<=H;u++){
  for(let i=0;i<P.length;i++){const p=rows[i][0];while(P[i]*p<=n)P[i]*=p;}
  assert(2n*q<n&&n<3n*q,'fixed ramified band');
  if(6n*P[0]<4n*n&&4n*n<7n*P[0])count++;
  n*=49n;q*=49n;
 }
 return count;
};

const gcdBig=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const rationalH=n=>{let a=0n,b=1n;for(let i=1n;i<=n;i++){a=a*i+b;b=b*i;const g=gcdBig(a,b);a/=g;b/=g;}return [a,b];};
const tree=(p)=>{
 const pending=Array.from({length:p-1},(_,i)=>i+1),selected=[],P=BigInt(p);let tested=0;
 for(let i=0;i<pending.length;i++){
  const k=pending[i],[a,b]=rationalH(BigInt(k));tested++;
  if(b%P!==0n&&a%P===0n){selected.push(k);for(let j=0;j<p;j++)pending.push(p*k+j);}
 }
 return {p,selected,tested};
};
const h3=tree(3),h5=tree(5);
assert(h3.selected.join(',')==='2,7,22'&&h5.selected.join(',')==='4,20,24','complete positive harmonic trees');
const count=scan(5000);
assert(count>=1,'actual exact scan');
console.log(JSON.stringify({firstDegree:Number(N),leastWitness:7,harmonicRows:h3.tested+h5.tested,stableFive,stableThree,dyadicDirectChecks:4,gridBound:String(multiplier),hits:count,total:5001}));
