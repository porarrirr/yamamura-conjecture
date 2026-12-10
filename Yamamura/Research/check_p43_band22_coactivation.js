'use strict';
const P=43n,z0=16n,M=22n,order=7n,check=(b,s)=>{if(!b)throw Error(s);};
const pow=(a,e,p)=>{let y=1n;while(e){if(e&1n)y=y*a%p;a=a*a%p;e>>=1n;}return y;};
const cache=new Map();
function sum(k,h){
 const p=P**BigInt(h),z=pow(z0,p/P,p),limit=k%(order*p),key=[h,limit].join(",");
 if(cache.has(key))return cache.get(key);
 let f=0n,x=1n;for(let i=1n;i<=limit;i++){x=x*z%p;if(i%P)f=(f+x*pow(i,p-p/P-1n,p))%p;}
 cache.set(key,f);return f;
}
function layer(n,h){
 let r=0n,p=1n;for(let i=0;i<h;i++){r+=p*sum(n/(P**BigInt(h-1-i)),h-i);p*=P;}
 return r%p;
}
let live=[M*P+3n];check(layer(live[0],2)===0n,"known singular linear second digit");
const leaves=[];
for(let h=3;h<=6&&live.length;h++){
 const next=[];let exits=0;
 for(const r of live)for(let d=0n;d<P;d++){
  const n=r*P+d,q=layer(n,h);
  if(q){
   check(q%(P**BigInt(h-1))===0n,"previous prefix zero");exits++;
  }else next.push(n);
 }
 leaves.push({depth:h-1,exits,live:next.map(String)});
 live=next;
}
check(live.length===0,"all deeper linear cases closed by six digits");
const isqrt=n=>{if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);
 for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}};
const L=M*P*P+3n*P;let actual=null;
for(let e=4;e<=60&&!actual;e++){
 const scale=P**BigInt(e-2);
 let lo=L*scale,hi=(L+1n)*scale-1n;
 const k0=lo.toString(2).length-1,k1=hi.toString(2).length-1;
 for(let k=k0;k<=k1&&!actual;k++){
  const t=1n<<BigInt(k),lower=(3n*t/2n)+1n,upper=(7n*t/4n)-1n;
  const a=lo>lower?lo:lower,b=hi<upper?hi:upper;if(a>b)continue;
  const step=13251n;let u=(isqrt(a-1n)+step)/step;if(!(u&1n))u++;
  while(u%P===0n)u+=2n;
  const s=u*step,n=s*s;if(n>b)continue;
  check(n%5679n===0n&&n%7n===0n&&n%P!==0n,"both odd stations active");
  const first=layer(n/scale,3);
  check(first!==0n&&first%P**2n===0n,"actual linear depth two");
  actual={n:String(n),s:String(s),e,first:String(first/(P*P))};
 }
}
check(actual!==null,"strict Q3 seed");
console.log({leaves,actual});

const A=BigInt(actual.n),p=43,mod=x=>(x%p+p)%p;
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c.map(mod));};
const iv=x=>Number(pow(BigInt(x),41n,43n));
const rem=(a,b)=>{a=a.slice();const w=iv(b.at(-1));while(a.length>=b.length){
 let j=a.length-b.length,v=a.at(-1)*w%p;for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-v*b[i]);trim(a);
 }return a;};
const H=Array.from({length:22},(_,i)=>iv(i+1));let f=[0,1],g=[1],E=A;
while(E){if(E&1n)g=rem(mul(g,f),H);E>>=1n;if(E)f=rem(mul(f,f),H);}
g[0]=mod(g[0]-1);let u=H,v=trim(g);while(v.length)[u,v]=[v,rem(u,v)];
const w=iv(u.at(-1)),mask=u.map(x=>x*w%p),expected=mul([27,1],[37,36,14,1]);
check(mask.join(",")===expected.join(","),"independent actual all-conductor mask");
const Q=1n<<BigInt(A.toString(2).length-1),q=P**BigInt(actual.e-2);
const l=A-3n*Q/2n,r=7n*Q/4n-A,l2=A-L*q,r2=(L+1n)*q-A;
check(l>0n&&r>0n&&l2>0n&&r2>0n,"interior recurrence margins");
const G2=A/(l<r?l:r)+2n,G43=4n*A/(l2<r2?l2:r2)+5n;
check(27n**4n>43n*10n**4n,"log 43 <4");
const x=leaves.map(a=>[a.depth,a.exits,a.live]);
check(JSON.stringify(x)===JSON.stringify([[2,42,["40838"]],[3,42,["1756043"]],[4,43,[]]]),"full exact linear subtree");
console.log({mask,exactDiscriminantValuation:String(5n-BigInt(actual.e)*(A-1n)),grid:String(G2*G43)});
