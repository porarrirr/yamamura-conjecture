const check=(b,s)=>{if(!b)throw Error(s);};
const pow=(a,e,p)=>{let x=1;while(e){if(e%2)x=x*a%p;a=a*a%p;e=Math.floor(e/2);}return x;};
const g=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const val=(a,q)=>{let e=0;while(a%q===0){a/=q;e++;}return e;};
const lg=(m,q)=>{let e=0;while(m>=q){m=Math.floor(m/q);e++;}return e;};
const mod=(x,p)=>(x%p+p)%p;
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const rem=(a,b,p)=>{a=a.slice();const u=pow(b.at(-1),p-2,p);while(a.length>=b.length){let i=a.length-b.length,w=a.at(-1)*u%p;for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-w*b[j],p);trim(a);}return a;};
const gcd=(a,b,p)=>{while(b.length)[a,b]=[b,rem(a,b,p)];const v=pow(a.at(-1),p-2,p);return a.map(x=>x*v%p);};
const xpower=(K,H,p)=>{
 const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
 return rem(trim(c.map(x=>x%p)),H,p);};
 K=BigInt(K);let a=[0,1],b=[1];
 while(K){if(K&1n)b=mul(b,a);K>>=1n;if(K)a=mul(a,a);}return b;
};
const divideX1=(a,p)=>{const c=Array(a.length-1);let v=a.at(-1);
 for(let j=c.length-1;j>=0;j--){c[j]=v;v=mod(a[j]+v,p);}check(!v,"X−1 exact");return c;};
const normUnit=(p,m,extra=[1])=> {
 const K=Array.from({length:m},(_,i)=>pow(i+1,p-2,p)),F=mulLocal(mulLocal(K,[p-1,1]),extra);
 function mulLocal(a,b){
  if(!a.length||!b.length)return [];
  const c=Array(a.length+b.length-1).fill(0);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return trim(c.map(x=>x%p));
 }
 const rem0=(a,b)=>rem(a,b,p),scale=(a,v)=>trim(a.map(x=>x*v%p));
 const add=(a,b,k)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)+k*(b[i]??0),p)));
 const div=(a,b)=>{
  a=a.slice();const u=pow(b.at(-1),p-2,p),z=Array(Math.max(0,a.length-b.length+1)).fill(0);
  while(a.length>=b.length){const j=a.length-b.length,w=a.at(-1)*u%p;z[j]=w;for(let k=0;k<b.length;k++)a[j+k]=mod(a[j+k]-w*b[k],p);trim(a);}
  check(!a.length,"exact quotient");return trim(z);
 };
 const polyPow=(a,E,Q)=>{
  let r=[1];while(E){if(E&1n)r=rem0(mulLocal(r,a),Q);E>>=1n;if(E)a=rem0(mulLocal(a,a),Q);}return r;
 };
 const pG=(a,b)=>gcd(a,b,p);
 const S=div(F,pG(F,trim(F.slice(1).map((x,i)=>x*(i+1)%p)))),degrees=[];
 let W=rem0([0,1],S),left=S;
 for(let d=1;left.length>1;d++){
  check(d<=m,"factor degree termination");
  W=polyPow(W,BigInt(p),S);const z=pG(left,add(W,[0,1],-1));
  if(z.length>1){check((z.length-1)%d===0,"distinct factor degrees");degrees.push(d);left=div(left,z);}
 }
 const gB=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 let L=1n;
 for(const d of degrees){const M=BigInt(p)**BigInt(d)-1n;L=L/gB(L,M)*M;}
 L*=BigInt(p);
 const nrm=(G)=>{
  let a=scale(K,pow(K.at(-1),p-2,p)),b=G,s=1;
  while(b.length>1){
   const u=a.length-1,v=b.length-1,r=rem0(a,b);
   if(!r.length)return 0;
   if(u*v%2)s=mod(-s,p);
   s=s*pow(b.at(-1),u+1-r.length,p)%p;[a,b]=[b,r];
  }
  return b.length?s*pow(b[0],a.length-1,p)%p:0;
 };
 const func=(n,checkFull=false)=>{
  const w=polyPow(rem0([0,1],F),n%L,F),t=div(add(w,[1],-1),[p-1,1]),a=nrm(t);
  if(checkFull){
   const t0=div(add(polyPow(rem0([0,1],F),n,F),[1],-1),[p-1,1]);
   check(t.join(",")===t0.join(","),"exact period vs full exponent");
   const d=K.length-1,M=Array.from({length:d},()=>Array(d).fill(0));
   for(let i=0;i<d;i++){
    const a=rem0(Array(i).fill(0).concat(t0),K);
    for(let j=0;j<d;j++)M[j][i]=a[j]??0;
   }
   let D=1;
   for(let i=0;i<d;i++){
    let j=i;while(j<d&&!M[j][i])j++;
    if(j===d){D=0;break;}if(j!==i){[M[j],M[i]]=[M[i],M[j]];D=mod(-D,p);}
    D=D*M[i][i]%p;const iv=pow(M[i][i],p-2,p);
    for(let j=i+1;j<d;j++){const q=M[j][i]*iv%p;for(let k=i;k<d;k++)M[j][k]=mod(M[j][k]-q*M[i][k],p);}
   }
   check(D===a,"resultant vs exact multiplication determinant");
  }
  return a;
 };func.period=L;return func;
};

const n=3n**30n*7n**36n;
let special;
{
const P=47,pp=P*P,SPEC=[
 {m:6,z:17,ord:13251},{m:16,z:40,ord:39753},{m:22,z:16,ord:5679}
];
const ck=(b,s)=>{if(!b)throw Error(s);};
const mod=(x,p=P)=>(x%p+p)%p;
const ip=(x,e,p=P)=>{let v=1;while(e){if(e%2)v=v*x%p;x=x*x%p;e=Math.floor(e/2);}return v;};
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const mul=(a,b,q=P)=>{
 if(!a.length||!b.length)return [];
 const c=Array(a.length+b.length-1).fill(0);
 a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return trim(c.map(x=>mod(x,q)));
};
const div=(a,b,q=P)=>{
 a=a.slice();const u=ip(b.at(-1),q===P?P-2:P*(P-1)-1,q),z=Array(Math.max(0,a.length-b.length+1)).fill(0);
 while(a.length>=b.length){const j=a.length-b.length,w=a.at(-1)*u%q;z[j]=w;
 for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-w*b[i],q);trim(a);}
 return [trim(z),a];
};
const rem=(a,b,q=P)=>div(a,b,q)[1];
const gcd=(a,b)=>{while(b.length)[a,b]=[b,rem(a,b)];const v=ip(a.at(-1),P-2);return a.map(x=>x*v%P);};
const sub=(a,b,q=P)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)-(b[i]??0),q)));
const add=(a,b,q=P,k=1)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)+k*(b[i]??0),q)));
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const rpow=(x,e,f,q=P)=>{
 let v=[1];while(e){if(e%2)v=rem(mul(v,x,q),f,q);x=rem(mul(x,x,q),f,q);e=Math.floor(e/2);}return v;
};
const inv43=v=>ip(v,P-2),inv1849=v=>ip(v,P*(P-1)-1,pp);
const x=[0,1];for(let j=2;j*j<=631;j++)ck(631%j!==0,"631 prime");
const exactDivide=(a,b)=>{const [q,r]=div(a,b);ck(!r.length,"polynomial exact division");return q;};
const norm=(a,C)=>{const r=rpow(a,1+P+P*P,C);ck(r.length===1,"nonzero norm digit");return r[0];};
const detNorm=(u,C)=>{
 const d=C.length-1,A=Array.from({length:d},()=>Array(d).fill(0));
 for(let j=0;j<d;j++){
  const v=rem(Array(j).fill(0).concat(u),C);
  for(let i=0;i<d;i++)A[i][j]=v[i]??0;
 }
 let det=1;
 for(let i=0;i<d;i++){
  let j=i;while(j<d&&!A[j][i])j++;if(j===d)return 0;
  if(j!==i){[A[j],A[i]]=[A[i],A[j]];det=mod(-det);}
  det=det*A[i][i]%P;const v=inv43(A[i][i]);
  for(let k=i+1;k<d;k++){const a=A[k][i]*v%P;for(let l=i;l<d;l++)A[k][l]=mod(A[k][l]-a*A[i][l]);}
 }
 return det;
};
const directLayer=(m,d,e,F)=>{
 const h=F.length-1,w=rpow(x,P**h,F,pp),w0=rpow(w,P**(e%h),F,pp),w1=rpow(w,P**((e+h-1)%h),F,pp);
 // w is a Teichmuller lift; reduction of x as a root also handles degree 1.
 let a=e===1?[P]:[],v=[1],u=[1];
 for(let j=1;j<=m;j++){
  v=rem(mul(v,w0,pp),F,pp);a=add(a,v,pp,inv1849(j));
 }
 for(let j=1;j<=m*P+d;j++){
  u=rem(mul(u,w1,pp),F,pp);
  if(j%P)a=add(a,u,pp,P*inv43(j%P));
 }
 ck(a.every(v=>v%P===0),"direct normalized zero at p");return trim(a.map(v=>v/P));
};

const m=18,e=26,d=14,S=[1,1,1],H=[0,...Array.from({length:m},(_,i)=>inv43(i+1))],G0=mul(S,[P-1,1]),M0=mul(H,G0);
const bw=(x,N,F)=>{let y=[1];while(N){if(N&1n)y=rem(mul(y,x),F);x=rem(mul(x,x),F);N>>=1n;}return y;};
ck(eq(gcd(H,sub(bw(x,n,H),[1])),S),"complete actual p47 mask");
const Q=exactDivide(sub(bw(x,n,M0),[1]),G0),regular=detNorm(Q,H);
const a=directLayer(m,d,e,S),U=mod(regular*detNorm(a,S));
ck(eq(a,[15,16])&&regular===17&&U===8&&ip(U,23)===1,"p47 exact square angular unit");
special={m,e,d,degree:S.length-1,first:a,regular,unit:U};
}
const ps=[11,13,17,19,23,29,31,37,41,43,47,53,59],gcdBig=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
let modulus=1n,box=1n,maxPower7=0;
const Q=1n<<BigInt(n.toString(2).length-1),dl=n-3n*Q/2n,dr=7n*Q/4n-n;
check(dl>0n&&dr>0n,"strict Q3");box*=n/(dl<dr?dl:dr)+2n;
const summary=[];
for(const p of ps){
 const q=BigInt(p);let pe=1n,e=0;while(pe*q<=n){pe*=q;e++;}
 const m=Number(n/pe),extra=p===47?[1,1,1]:[1],fn=normUnit(p,m,extra);
 const u=p===47?special.unit:m===1?1:fn(n,true),symbol=pow(u,(p-1)/2,p);
 check(u&&(p===59?symbol===58:symbol===1),"square through 53 and nonresidue at 59");
 if(p===47)check(m===special.m&&e===special.e&&Number(n/(pe/q)%q)===special.d,"actual p47 phase");
 let L=fn.period,a=0;while(L%7n===0n){L/=7n;a++;}
 check(a<=36,"initial 7-primary period saturated");maxPower7=Math.max(maxPower7,a);
 if(m>1)modulus=modulus/gcdBig(modulus,L)*L;
 const lo=p===47?BigInt(m*p+special.d)*(pe/q):BigInt(m)*pe,hi=lo+(p===47?pe/q:pe),l=n-lo,r=hi-n;
 check(l>0n&&r>0n,"strict leading margin");const z=l<r?l:r,grid=5n*n/z+6n;
 check(5n*n<(grid-5n)*z,"verified margin bound");box*=grid;summary.push([p,m,u,symbol]);
}
check(27n**5n>59n*10n**5n&&3n**30n/7n**16n===6n&&3n**30n<7n**17n,"strict bounds and fixed p7 band");
console.log({n:String(n),summary,special,modulus:String(modulus),modulusBits:modulus.toString(2).length,maxPower7,grid:String(box),least:59});
