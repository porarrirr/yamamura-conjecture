"use strict";
const ok=(v,s)=>{if(!v)throw Error(s??"check");};
const cyclo=new Map;
function phi(n){
 if(cyclo.has(n))return cyclo.get(n);
 let f=Array(n+1).fill(0n);f[0]=-1n;f[n]=1n;
 for(let d=1;d<n;++d)if(n%d===0){
  const g=phi(d),r=Array(f.length-g.length+1).fill(0n);
  for(let j=f.length-g.length;j>=0;--j){
   const a=f[j+g.length-1];r[j]=a;
   for(let i=0;i<g.length;++i)f[i+j]-=a*g[i];
  }ok(f.every(a=>a===0n));f=r;
 }
 cyclo.set(n,f);return f;
}
function inverse(x,M){let a=M,b=x,u=0n,v=1n;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}ok(a===1n);return (u%M+M)%M;}
const vp=(n,p)=>{let r=0;while(n%p===0){++r;n/=p;}return r;};
function ring(d,M){
 const F=phi(d),D=F.length-1,md=x=>(x%M+M)%M;
 function C(c){return Array.from({length:D},(_,i)=>i?0n:md(c));}
 function diff(a,b){return a.map((x,i)=>md(x-b[i]));}
 function add(a,b){return a.map((x,i)=>md(x+b[i]));}
 function times(c,a){return a.map(x=>md(c*x));}
 function mul(a,b){
  const z=Array(2*D-1).fill(0n);
  for(let i=0;i<D;++i)if(a[i])for(let j=0;j<D;++j)if(b[j])z[i+j]+=a[i]*b[j];
  for(let i=2*D-2;i>=D;--i){const w=md(z[i]);if(w)for(let j=0;j<D;++j)z[i-D+j]-=w*F[j];}
  return z.slice(0,D).map(md);
 }
 function pw(a,e){let z=C(1n);for(;e;e=Math.floor(e/2),a=mul(a,a))if(e%2)z=mul(z,a);return z;}
 return {C,add,diff,times,mul,pw,d:D};
}
const rows=[
 [25,31,5], [25,11,5], [441,7,3], [441,7,21], [225,3,5], [225,3,15],
 [225,5,3], [225,5,15], [1225,5,7], [1225,5,35],
];
let checks=0,quadratic=0,sharp2=0,sharp3=0,cubicLoss=0,cubic=0;
const report=[];
for(const [n,p,d] of rows){
 const P=BigInt(p),v=vp(n,p);let e=0;for(let q=p;q<=n;q*=p)++e;
 ok(n%d===0 && d/p**vp(d,p)>1);
 for(let a of [1,2]) {
  const max=e+v+4*a+3, M=P**BigInt(max);
  const A=ring(d,M),X=A.C(0n);X[1]=1n;
  const f=[];
  for(let j=1;j<=n;++j){const w=vp(j,p);f[j]=P**BigInt(e-w)*inverse(BigInt(j)/P**BigInt(w),M)%M;}
  function evalF(x){let z=A.C(0n);for(let j=n;j>=1;--j){z=A.mul(z,x);z[0]=(z[0]+f[j])%M;}
   z=A.mul(z,x);z[0]=(z[0]+P**BigInt(e))%M;return z;}
  function val(x){let k=max;for(let y of x)if(y!==0n){let j=0;while(y%P===0n){++j;y/=P;}k=Math.min(k,j);}return k;}
  const base=evalF(X);
  for(const eta of [A.C(1n),X]){
   const z=A.add(X,A.times(P**BigInt(a),eta));
   const err=A.diff(evalF(z),base), d1=val(err);
   ok(d1>=e+v+2*a,"quadratic threshold");++checks;
   if(d1===e+v+2*a)++sharp2;
   const nx=A.diff(A.pw(z,n),A.C(1n));ok(val(nx)>=v+a);
   const B=nx.map(y=>y/P**BigInt(v));
   const D=A.diff(A.times(BigInt(n)/P**BigInt(v),A.mul(A.pw(z,n-1),A.diff(z,A.C(1n)))),B);
   const qerr=A.diff(A.times(2n,A.mul(D,err)),A.times(P**BigInt(e+v),A.mul(B,B)));
   const d2=val(qerr);ok(d2>=e+v+3*a-(p===3?1:0),"cubic threshold");++quadratic;
   if(d2===e+v+3*a-(p===3?1:0))++sharp3;
   if(p===3&&d2===e+v+3*a-1)++cubicLoss;
   
   const zz=A.diff(z,A.C(1n)),zz2=A.mul(zz,zz),B2=A.mul(B,B),D2=A.mul(D,D);
   const E=A.add(A.diff(A.times(BigInt(n)*BigInt(n-1)/2n/P**BigInt(v),A.mul(A.pw(z,n-2),zz2)),
     A.times(BigInt(n)/P**BigInt(v),A.mul(A.pw(z,n-1),zz))),B);
   const ce=A.diff(A.diff(A.times(6n,A.mul(A.mul(D2,D),err)),
     A.times(3n*P**BigInt(e+v),A.mul(D2,B2))),A.times(2n*P**BigInt(e+v),A.mul(E,A.mul(B2,B))));
   const d3=val(ce);ok(d3>=e+v+4*a,"quartic threshold after clearing 6");++cubic;
   report.push([n,p,d,a,d1,d2,d3]);
  }
 }
}
ok(sharp2>0&&cubicLoss>0);
console.log(JSON.stringify({checks,quadratic,cubic,sharp2,sharp3,cubicLoss,report}));
