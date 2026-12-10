'use strict';
const P=43,pp=P*P,SPEC=[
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
const all=[];
for(const spec of SPEC){
 const {m,z,ord}=spec;
 const H=[0,...Array.from({length:m},(_,i)=>inv43(i+1))];
 const g1=gcd(H,sub(rpow(x,P,H),x)),g3=gcd(H,sub(rpow(x,P**3,H),x));
 const cubics=exactDivide(g3,g1);let C=[];
 for(let a=1;a<P&&!C.length;a++)for(let b=0;b<P&&!C.length;b++)for(let c=0;c<P&&!C.length;c++){
  const t=[a,b,c,1];if(!rem(cubics,t).length&&eq(rpow(x,ord,t),[1]))C=t;
 }
 ck(C.length===4&&gcd(C,sub(rpow(x,P,C),x)).length===1&&eq(rpow(x,P**3,C),x),"cubic irreducible");
 ck(eq(rpow(x,ord,C),[1])&&[3,7,631].filter(q=>ord%q===0).every(q=>!eq(rpow(x,ord/q,C),[1])),"exact odd order");
 const w=rpow(x,P**3,C,pp);
 ck(eq(trim(w.map(a=>a%P)),x)&&eq(rpow(w,ord,C,pp),[1]),"cubic Teichmuller lift");
 const w1=rpow(w,P**2,C,pp);
 let leading=[],one=[1];
 for(let j=1;j<=m;j++){one=rem(mul(one,w,pp),C,pp);leading=add(leading,one,pp,inv1849(j));}
 ck(leading.every(a=>a%P===0),"leading zero");
 let pref=[],y=[1];const cub=[],lin=[],bad=[[],[]];
 for(let j=1;j<=m*P+(P-1);j++){
  y=rem(mul(y,w1,pp),C,pp);
  if(j%P)pref=add(pref,y,P,inv43(j%P));
  if(j<m*P)continue;
  const j2=j-m*P,raw=add(leading,pref,pp,P),digit=trim(raw.map(a=>a/P));
  const shift0=add(digit,[1]);
  if(!digit.length)bad[1].push(j2);if(!shift0.length)bad[0].push(j2);
  cub.push(digit);
 }
 const tz=ip(z,P,pp);let top=0;
 for(let j=1;j<=m;j++)top=(top+ip(tz,j,pp)*inv1849(j))%pp;
 ck(top%P===0,"linear leading zero");let s=0;
 for(let j=1;j<=m*P+P-1;j++){
  if(j%P)s=mod(s+ip(z,j)*inv43(j%P));
  if(j>=m*P)lin.push(mod(top/P+s));
 }
 ck(cub.length===P&&lin.length===P,"all digits covered");
 console.log({m,z,C,ord,badCubicE1:bad[0],badCubicEge2:bad[1],
  badLinearEge2:lin.flatMap((v,i)=>v?[]:[i]),norm0:norm(cub[0],C),lin0:lin[0],
  g1:g1,g3:g3});
 all.push({...spec,H,C,cub,lin});
}

const classify=(data)=>{
 const {m,z,C,H,cub,lin}=data;ck(m===6,"band six");
 const Q=mul([mod(-z),1],C),D=trim(Q.slice(1).map((v,i)=>v*(i+1)%P));
 const g=mul(mul(mul(x,[mod(-z),1]),[z,1]),C);
 ck(eq(g,H.map(h=>h*6%P)),"complete factored H_6");
 const ev=(f,t)=>f.reduceRight((r,c)=>mod(r*t+c),0);
 const D0=inv43(Q[0]),b=P-z;
 const Dminus=mod(-2*inv43(b-1)*inv43(ev(Q,b)));
 const Dplus=inv43(mod(z*(z-1)*ev(D,z)));
 const Dc=inv43(norm(rem(mul(mul(x,[P-1,1]),D),C),C));
 const coeff=mod(D0*Dminus*Dplus*Dc);ck(coeff!==0,"normalized regular part");
 const good=[[],[]],bad=[[],[]];
 for(let j=0;j<2;j++)for(let i=0;i<P;i++){
  const u=mod(lin[i]+(j?0:1))*norm(add(cub[i],[j?0:1]),C)%P;
  const t=ip(mod(coeff*u),21);
  ck(t===1||t===P-1,"angular unit nonzero");
  (t===P-1?good:bad)[j].push(i);
 }
 console.log({coeff,regular:[D0,Dminus,Dplus,Dc],nonsquareE1:good[0],nonsquareEge2:good[1]});
 return {coeff,good,bad};
};
const angular=classify(all[0]);
const samples=[null,null];
for(let q=1;q<20000;q+=2)if(q%43){
 const n=(13251n*BigInt(q))**2n,t=1n<<BigInt(n.toString(2).length-1);
 if(2n*n<3n*t||4n*n>=7n*t)continue;
 let pe=1n,e=0;while(pe*43n<=n){pe*=43n;e++;}
 if(n/pe!==6n||e<2)continue;
 const d=Number((n/(pe/43n))%43n),flag=angular.good[1].includes(d)?1:0;
 if(!samples[flag])samples[flag]={n:String(n),s:String(13251n*BigInt(q)),q,e,d,flag};
 if(samples.every(Boolean))break;
}
console.log({samples});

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
let independent=0;
for(const d0 of all)for(let e=1;e<=3;e++)for(let j=0;j<P;j++){
 const u=directLayer(d0.m,j,e,d0.C),v=directLayer(d0.m,j,e,[mod(-d0.z),1]);
 ck(detNorm(u,d0.C)===norm(add(d0.cub[j],[e===1?1:0]),d0.C),"direct cube layers and independent determinant");
 ck((v[0]??0)===mod(d0.lin[j]+(e===1?1:0)),"direct linear layers");independent++;
}
const comp=(data,n)=>{
 const {H,z,C}=data,S=mul([mod(-z),1],C),G0=mul(S,[P-1,1]),M0=mul(H,G0);
 const powBig=(x,e,F)=>{let y=[1];while(e){if(e&1n)y=rem(mul(y,x),F);x=rem(mul(x,x),F);e>>=1n;}return y;};
 const mask=gcd(H,sub(powBig(x,n,H),[1]));ck(eq(mask,S),"complete actual support cross-check");
 const quotient=exactDivide(sub(powBig(x,n,M0),[1]),G0);
 const reg=detNorm(quotient,H);
 ck(reg!==0&&ip(mod(reg*inv43(angular.coeff)),21)===1,"regular symbol from independent determinant");
 return reg;
};
for(const s0 of samples){
 ck(s0,"both local squareclasses occur");
 const data=all[0],w=directLayer(data.m,s0.d,s0.e,data.C),l=directLayer(data.m,s0.d,s0.e,[mod(-data.z),1]);
 const reg=comp(data,BigInt(s0.n)),U=mod(reg*detNorm(w,data.C)*(l[0]??0));
 ck(ip(U,21)===(s0.flag?P-1:1),"actual angular total symbol");
 console.log({exactSample:{...s0,regular:reg,angularUnit:U,vDisc:String(4n-BigInt(s0.e)*(BigInt(s0.n)-1n))}});
}
const n0=BigInt(samples[1].n),scale=43n**6n,bin=1n<<BigInt(n0.toString(2).length-1);
ck(7n*n0<(120n-7n)*(n0-3n*bin/2n)&&7n*n0<(120n-7n)*(7n*bin/4n-n0),"base two rational window");
ck(4n*n0<(1024n-4n)*(n0-282n*scale)&&4n*n0<(1024n-4n)*(286n*scale-n0),"base 43 rational window");
ck([24,25,26,27].every(k=>angular.good[1].includes(k)),"whole interval angular rescue");
const nonseed=n0*9n**77n,spow=43n**52n,t0=1n<<BigInt(nonseed.toString(2).length-1);
ck(2n*nonseed>3n*t0&&4n*nonseed<7n*t0&&nonseed/spow===6n&&angular.good[1].includes(Number(nonseed/(spow/43n)%43n)),"exact nonseed return");
console.log({independentLayerControls:independent,secondGrid:12288,explicitNonseedExponent:77});
