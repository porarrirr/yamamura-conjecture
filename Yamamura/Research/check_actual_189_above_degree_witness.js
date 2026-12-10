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

const bipow=(m,x,e)=>{let r=1n;while(e){if(e&1n)r=r*x%m;x=x*x%m;e>>=1n;}return r;};
const invWithMod=(a,m)=>{
 let b=m,u=1n,v=0n;
 while(b){const d=a/b;[a,b]=[b,a%b];[u,v]=[v,u-d*v];}
 check(a===1n,'unit during independent Euclidean check');return md(u,m);
};

const divisors=n=>{const out=[];for(let d=1;d*d<=n;d++)if(n%d===0){out.push(d);if(n!==d*d)out.push(n/d);}return out.sort((a,b)=>a-b);};
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};

const localGeometricMasks=(n,p,k=3)=>{
 const P=BigInt(p);check(BigInt(n)<P&&BP_Local(P,BigInt(k),21n)===1n,'marked prime and splitting base');
 const L=Number(gcd0(BigInt(n),P**BigInt(k)-1n));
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

const n=1750329;
const certify=(p,z,wantL,wantEta)=>{
const P=BigInt(p);
for(let q=2;q*q<=p;q++)check(p%q!==0,'prime trial division');
check(BigInt(n)===1323n**2n&&6*2**20<4*n&&4*n<7*2**20&&n<p,'hard square and above degree');
check(bipow(P,z,189n)===1n&&bipow(P,z,63n)!==1n&&bipow(P,z,27n)!==1n,'actual primitive order 189');
const masks=localGeometricMasks(n,p,1);
check(masks.L===wantL&&masks.delta===1&&masks.rows.length===1&&masks.rows[0].f===1&&masks.rows[0].mask.join(',')===[String(P-z),'1'].join(','),'complete stationary mask over Qp residue input');
const eta=[1,2,4,8,16,31,32,47,55,59,61,62].reduce((v,j)=>(v+bipow(P,z,3n*BigInt(j)))%P,0n);
const etaConj=md((14n+eta-eta*eta)*invWithMod(2n,P),P);
const beta=(1n+eta)*invWithMod(md(1n+etaConj,P),P)%P;
check(eta===wantEta&&bipow(P,beta,(P-1n)/2n)===P-1n,'specific active cubic label beta mark');
const M=P*P,fac=Array(n+1);fac[0]=1n;
for(let k=1;k<=n;k++)fac[k]=fac[k-1]*BigInt(k)%M;
let u=invWithMod(fac[n],M),H=0n;
for(let k=n;k>0;k--){
 const a=u*fac[k-1]%M;u=u*BigInt(k)%M;
 H=(H+a)*z%M;
}
const value=(1n+H)%M;
check(value%P===0n&&value!==0n,'exact depth one at original stationary value');
return {n,p,root:String(z),eta:String(eta),beta:String(beta),harmonicOverP:String(value/P),masks};
};
console.log(JSON.stringify(certify(103418533,101661808n,567,78599707n)));
console.log(JSON.stringify(certify(438521581,244925164n,1323,103603668n)));
