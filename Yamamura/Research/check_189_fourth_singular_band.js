'use strict';
// An independent exact polynomial and harmonic replay of the p=71821 band.
const p=71821,P=BigInt(p),n=466948881n,z=54997,m=6501,d=m-1,M=P*P;
const ck=(b,s)=>{if(!b)throw Error(s);};
const mod=x=>(x%p+p)%p;
const pow=(x,e,q=P)=>{let a=BigInt(x),v=1n;while(e){if(e&1n)v=v*a%q;a=a*a%q;e>>=1n;}return v;};
for(let q=2;q*q<=p;q++)ck(p%q!==0,"trial primality");
ck(n===3n**4n*7n**8n&&n/P===BigInt(m)&&n%P===40560n&&n<M,"seed");
ck(pow(z,189n)===1n&&pow(z,63n)!==1n&&pow(z,27n)!==1n,"exact order");
ck((p-1)%189===0&&(p-1)%49!==0&&7**4<=d&&d<7**5,"7-primary saturation");
const inv=new Uint32Array(p);inv[1]=1;
for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
const H=Array.from({length:m},(_,i)=>inv[i+1]*m%p);ck(H[d]===1,"monic");
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const pack=a=>BigInt("0x"+a.slice().reverse().map(x=>x.toString(16).padStart(12,"0")).join(""));
const conv=(a,b)=>{
 if(!a.length||!b.length)return [];
 ck(Math.min(a.length,b.length)*(p-1)**2<2**48,"no Kronecker carry");
 const hex=(pack(a)*pack(b)).toString(16),out=Array(a.length+b.length-1).fill(0);
 for(let i=0,j=hex.length;i<out.length&&j>0;i++,j-=12)out[i]=parseInt(hex.slice(Math.max(0,j-12),j),16)%p;
 return out;
};
const hRev=H.slice().reverse(),rec=Array(d).fill(0);rec[0]=1;
for(let i=1;i<d;i++){
 let s=0;for(let j=1;j<=i;j++)s+=hRev[j]*rec[i-j];
 ck(Number.isSafeInteger(s),"safe reciprocal integer");rec[i]=mod(-s);
}
const inver=conv(hRev,rec);ck(inver[0]===1&&inver.slice(1,d).every(v=>v===0),"verified reciprocal series");
const reduce=a=>{
 if(a.length<=d)return trim(a);
 const len=a.length-d;
 ck(len<=rec.length,"reciprocal precision");
 const q=conv(a.slice(d).reverse(),rec.slice(0,len)).slice(0,len).reverse(),qh=conv(q,H);
 for(let i=d;i<a.length;i++)ck(a[i]===qh[i],"exact leading cancellation");
 return trim(a.slice(0,d).map((v,i)=>mod(v-qh[i])));
};
const modPow=e=>{let a=[0,1],y=[1];while(e){if(e&1n)y=reduce(conv(y,a));e>>=1n;if(e)a=reduce(conv(a,a));}return y;};
const rem=(a,b)=>{a=a.slice();const co=inv[b.at(-1)];while(a.length>=b.length){
 const j=a.length-b.length,w=a.at(-1)*co%p;
 for(let i=0;i<b.length;i++)a[j+i]=mod(a[j+i]-w*b[i]);trim(a);
}return a;};
const gcd=(a,b)=>{while(b.length)[a,b]=[b,rem(a,b)];const s=inv[a.at(-1)];return a.map(x=>x*s%p);};
for(const e of [n,3n**4n*7n**5n]){
 const r=modPow(e);r[0]=mod((r[0]??0)-1);let mask=gcd(H,trim(r));
 if(mask.reduce((s,v)=>mod(s+v),0)===0){
  // Remove X−1, which is never a root of G_n at the good prime.
  const q=Array(mask.length-1);let a=mask.at(-1);
  for(let i=q.length-1;i>=0;i--){q[i]=a;a=mod(mask[i]+a);}ck(a===0,"X−1 exact");
  mask=q;
 }
 ck(mask.length===2&&mask[1]===1&&mask[0]===p-z,"complete orbits: one linear root");
}
const xs=Array(189).fill(1);for(let i=1;i<189;i++)xs[i]=xs[i-1]*z%p;
let full=0,pre=0;
for(let k=1;k<p;k++){full=mod(full+xs[k%189]*inv[k]);if(k<=40560)pre=full;}
let top=P,geom=0n,w=1n,w2=1n,step=pow(z,P,M);
for(let j=1;j<=m;j++){
 geom=(geom+w)%P;w=w*BigInt(z)%P;w2=w2*step%M;top=(top+w2*pow(j,P*(P-1n)-1n,M))%M;
}
ck(top%P===0n,"leading station");
const base=Number((top/P-1n+BigInt(full)*geom)%P),mu=Number(w);
ck(full===22645&&pre===41060&&base===40005&&mu===6325,"independent folded values");
ck(mod(base+mu*pre+1)===39770,"known exact seed first digit");
const digits=idx=>{
 let s=0,zeros=[[],[]];
 for(let j=0;j<p;j++){
  if(j)s=mod(s+xs[j%189]*idx[j]);
  const y=mod(base+mu*s);
  if(y===0)zeros[1].push(j);if(y===p-1)zeros[0].push(j);
 }return zeros;
};
const alt=new Uint32Array(p),preprod=new Uint32Array(2048);
for(let first=1;first<p;first+=preprod.length){
 const l=Math.min(p-first,preprod.length);preprod[0]=first;
 for(let j=1;j<l;j++)preprod[j]=preprod[j-1]*(first+j)%p;
 let b=Number(pow(preprod[l-1],P-2n));
 for(let j=l-1;j>=0;j--){alt[first+j]=j?b*preprod[j-1]%p:b;b=b*(first+j)%p;}
 ck(b===1,"independent blocked reciprocals");
}
for(const v of [inv,alt])ck(digits(v).every(a=>!a.length),"complete second digit window at all e≥1");
ck(27n**12n>P*10n**12n,"log p<12");
ck(7n*n<(1280n-7n)*(7n*2n**26n-n)&&7n*n<(1280n-7n)*(n-3n*2n**27n),"Q3 seed margin");
ck(12n*n<(180000n-12n)*(BigInt(m+1)*P-n)&&12n*n<(180000n-12n)*(n-BigInt(m)*P),"base-p seed margin");
console.log({prime:p,seed:String(n),root:z,degree:d,base,mu,seedDigit:39770,checkedSecondDigits:p,exponents:"all e>=1",grid:23040000});
const k=1426650n,e=496540n,v=n*49n**k,pe=P**e,t=1n<<BigInt(v.toString(2).length-1);
ck(v/pe===BigInt(m)&&2n*v>3n*t&&4n*v<7n*t,"nonseed huge exact control");
console.log({k:String(k),e:String(e),bits:v.toString(2).length,second:String((v/(pe/P))%P)});
