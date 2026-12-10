'use strict';
// Exact prime-pool checks for the signed cross-conductor filter.
// This finite control uses synthetic cubic elements and a synthetic complementary norm X.
// It does not claim a Yamamura witness for these synthetic tuples.
const check=(b,s)=>{if(!b)throw Error(s);};
const mod=(v,m)=>(v%m+m)%m;
const abs=x=>x<0n?-x:x;
const gcd=(x,y)=>{let a=abs(x),b=abs(y);while(b)[a,b]=[b,a%b];return a;};
const power=(a,e,m)=>{let r=1n,x=mod(a,m);while(e){if(e&1n)r=r*x%m;x=x*x%m;e>>=1n;}return r;};
const inv=(v,m)=>{
 let a=mod(v,m),b=m,u=1n,w=0n;
 while(b){const q=a/b;[a,b]=[b,a%b];[u,w]=[w,u-q*w];}check(a===1n,"nonunit inverse");return mod(u,m);
};
const leg=(v,p)=>{const u=power(v,(p-1n)/2n,p);check(u===1n||u===p-1n,"nonunit sign");return u===1n?1:-1;};
const jacobi=(v,m)=>{
 let a=mod(v,m),n=m,s=1;
 while(a){
  while(a%2n===0n){a/=2n;if([3n,5n].includes(n%8n))s=-s;}
  if(a%4n===3n&&n%4n===3n)s=-s;
  [a,n]=[n%a,a];
 }return n===1n?s:0;
};
const strip=(x,d)=>{let a=x;while(a>1n){const g=gcd(a,d);if(g===1n)break;a/=g;}return a;};
const val=(a,p)=>{check(a!==0n,"zero exact integer");let v=0;while(a%p===0n){a/=p;v++;}return v;};
const f=x=>x**3n-21n*x-28n;
const adj=([a,b,c])=>[(a+21n*c)**2n-b*(21n*b+28n*c),28n*c*c-a*b,b*b-c*(a+21n*c)];
const norm=(Y,Q=adj(Y))=>Y[0]*Q[0]+28n*Y[2]*Q[1]+28n*Y[1]*Q[2];
const tag=(b,c)=>-2n*c*(b+3n*c);
const P=[379n,757n,1009n,2269n];
const lifts=P.map(p=>{
 const roots=Array.from({length:Number(p)},(_,i)=>BigInt(i)).filter(x=>f(x)%p===0n);
 check(roots.length===3&&p%63n===1n,"split control");
 return roots.map(x=>{for(let d=p;d<p**7n;d*=p)
   x=mod(x-d*mod(f(x)/d*inv(3n*x*x-21n,p),p),d*p);return x;
 }).sort((a,b)=>leg(-2n*(a+3n),p)-leg(-2n*(b+3n),p));
});
const interp=(p,roots,ds,salt)=>{
 const m=p**7n,Y=[0n,0n,0n];
 check(roots.every(r=>f(r)%m===0n),"Hensel lift");
 for(let i=0;i<3;i++){
  const [x,y,z]=[roots[i],roots[(i+1)%3],roots[(i+2)%3]];
  const u=BigInt(3+i+salt)*p**BigInt(ds[i])*inv((x-y)*(x-z),m);
  for(const [k,q] of [y*z,-y-z,1n].entries())Y[k]=mod(Y[k]+q*u,m);
 }
 // Decode the independently designated three depths, not just their sum.
 for(let i=0;i<3;i++)check(val(mod(Y[0]+Y[1]*roots[i]+Y[2]*roots[i]**2n,m),p)===ds[i],"interpolation");
 return Y;
};
const cert=(Y0,X0,ds0,exps0)=>{
 const content=Y0.map(abs).reduce(gcd);check(content>0n,"nonzero content");
 const Y=Y0.map(x=>x/content), X=X0*content**3n;
 const shifts=P.map((p,i)=>{const j=val(content,p);check(j===Math.min(...ds0[i]),"common local layer");return j;});
 const ds=ds0.map((v,i)=>v.map(d=>d-shifts[i])),exps=exps0.map((e,i)=>e+3*shifts[i]);
 const [a,b,c]=Y,[A,B,C]=adj(Y),N=norm(Y),h=gcd(B,C);
 check(h>0n&&N!==0n&&X>0n,"generic control");
 const pool=P.reduce((m,p)=>m*p**7n,1n),M=gcd(h,pool),H=strip(M,c);
 check(gcd(gcd(a,c),M)===1n,"no zero-rank content");
 const bigG=gcd(N,X),G=gcd(bigG,pool),L2=strip(G,H),L1=G/L2;
 const U=B/h,V=C/h,L1safe=strip(L1,V*(U+3n*V));
 const J=jacobi(tag(b,c),H),J1=jacobi(tag(U,V),L1safe),J2=jacobi(tag(B,C),L2);
 check(J!==0&&J1!==0&&J2!==0,"Jacobi units");
 let residual=1,j0=1,j1=1,j2=1,square=true,markedOddCross=0;
 for(let i=0;i<P.length;i++){
  const p=P[i],roots=lifts[i],d=ds[i],depth=d.reduce((x,y)=>x+y,0),e=exps[i],k=Math.min(depth,e);
  const signs=roots.map(r=>leg(-2n*(r+3n),p));
  const v=d.map((v,i)=>[v,i]).filter(x=>x[0]>0).sort((a,b)=>a[0]-b[0]);
  const direct=ds0[i].reduce((z,d,j)=>d%2?z*signs[j]:z,1);
  const normalized=d.reduce((z,d,j)=>d%2?z*signs[j]:z,1);
  check(direct===normalized,"rational content does not change beta mark");
  check(val(N,p)===depth&&val(G,p)===k,"exact norm and cross valuations");
  for(let j=0;j<d.length;j++)if(d[j]%2)residual*=signs[j];
  square&&=(depth+e)%2===0;
  if(v.length===2){
   check(val(h,p)===v[0][0],"exact minimum depth");
   if(v[0][0]%2)j0*=signs[v[0][1]]*signs[v[1][1]];
   if(v[1][0]>v[0][0]){
    check(V%p!==0n&&mod(U*inv(V,p),p)===roots[v[1][1]]%p,"excess-depth label");
    if(k%2){j1*=signs[v[1][1]];markedOddCross++;}
   }else if(k%2&&L1safe%p===0n){
    // Equal depths: a synthetic complementary factor can make the total odd.
    // If the safe numerator happens to be a unit there is no canonical excess label,
    // but its assigned sign is harmless whenever the total parity is even.
    j1*=leg(tag(U,V),p);
   }
  }else if(v.length===1){
   check(C%p!==0n&&mod(B*inv(C,p),p)===roots[v[0][1]]%p,"single zero label from adjugate");
   if(k%2){j2*=signs[v[0][1]];markedOddCross++;}
  }
 }
 check(J===j0&&J1===j1&&J2===j2,"independent sign products");
 check(!square||residual===J*J1*J2,"no false square obstruction");
 return {residual,J,J1,J2,square,markedOddCross,obstruction:residual!==J*J1*J2,bothNontrivial:H>1n&&G>1n};
};
let tests=0,square=0,obstructions=0,cross=0;
for(let k=0;k<120;k++){
 const ds=Array.from({length:4},(_,i)=>{
  const v=(k+i)%5,shift=(Math.floor(k/5)+i)%3;
  const d=[[0,1,0],[1,2,0],[1,1,0],[3,2,0],[0,0,0]][v];return d.map((_,l)=>d[(l+shift)%3]+((Math.floor(k/10)+i)%3));
 });
 const e=ds.map((d,i)=>{const D=d.reduce((a,b)=>a+b,0);return k%3===0?D+2*((k+i)%2):((k*9+i*7)%7);});
 let Y=[0n,0n,0n],M=1n,X=1n;
 for(let i=0;i<P.length;i++){
  const p=P[i],m=p**7n,x=interp(p,lifts[i],ds[i],k%11),mu=inv(M,m);
  for(let j=0;j<3;j++)Y[j]+=M*mod((x[j]-Y[j])*mu,m);M*=m;X*=p**BigInt(e[i]);
 }
 const r=cert(Y,X,ds,e);
 tests++;if(r.square)square++;if(r.obstruction){obstructions++;check(r.bothNontrivial,"mismatch with both caps nontrivial");}cross+=r.markedOddCross;
}
check(square>0&&obstructions>0&&cross>0,"nontrivial square and mismatched signed cases");
console.log({tests,square,obstructions,markedOddCross:cross});
