'use strict';
const MOD=(x,p)=>(x%p+p)%p;
const pow=(a,e,p)=>{let u=1;while(e){if(e%2)u=u*a%p;a=a*a%p;e=Math.floor(e/2);}return u;};
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const rem=(a,b,p)=>{
 a=a.slice();const iv=pow(b.at(-1),p-2,p);
 while(a.length>=b.length){let j=a.length-b.length,w=a.at(-1)*iv%p;
 for(let i=0;i<b.length;i++)a[i+j]=MOD(a[i+j]-w*b[i],p);
 trim(a);}return a;};
const gcd=(a,b,p)=>{while(b.length)[a,b]=[b,rem(a,b,p)];let w=pow(a.at(-1),p-2,p);return a.map(x=>x*w%p);};
const div=(a,b,p)=>{a=a.slice();const r=Array(Math.max(0,a.length-b.length+1)).fill(0),iv=pow(b.at(-1),p-2,p);
 while(a.length>=b.length){let j=a.length-b.length,w=a.at(-1)*iv%p;r[j]=w;for(let i=0;i<b.length;i++)a[i+j]=MOD(a[i+j]-w*b[i],p);trim(a);}
 if(a.length)throw Error("nonexact polynomial division");return trim(r);};
const rpow=(e,H,p)=>{
 let a=[0,1],r=[1];
 function mul(a,b){const x=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)x[i+j]=(x[i+j]+a[i]*b[j])%p;return rem(trim(x),H,p);}
 while(e){if(e%2)r=mul(r,a);e=Math.floor(e/2);if(e)a=mul(a,a);}return r;
};
const mask=(N,m,p)=>{
 if(m===1)return [1];
 if(m===2){const r=p-2;return pow(r,N,p)===1?[2,1]:[1];}
 const H=Array.from({length:m},(_,i)=>pow(i+1,p-2,p)),r=rpow(N,H,p);
 r[0]=MOD(r[0]-1,p);let g=gcd(H,trim(r),p);
 if(g.reduce((u,x)=>(u+x)%p,0)===0)g=div(g,[p-1,1],p);
 return g;
};

const ck=(b,s)=>{if(!b)throw Error(s);};
function shift(a,b,p){const c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]=(c[i+j]+x*y)%p));return trim(c);}
function determinantUnit(p,m,N){
 const H=Array.from({length:m},(_,i)=>pow(i+1,p-2,p)),M=shift(H,[p-1,1],p),a=rpow(N,M,p);
 a[0]=MOD(a[0]-1,p);const q=div(trim(a),[p-1,1],p),d=m-1;
 const v=Array.from({length:d},(_,i)=>rem(Array(i).fill(0).concat(q),H,p));let det=1;
 for(let i=0;i<d;i++){let j=i;while(j<d&&!v[j][i])j++;if(j===d)return 0;
  if(i!==j){[v[i],v[j]]=[v[j],v[i]];det=MOD(-det,p);}
  det=det*v[i][i]%p;const w=pow(v[i][i],p-2,p);
  for(let t=i+1;t<d;t++){let z=(v[t][i]??0)*w%p;
   for(let k=i;k<d;k++)v[t][k]=MOD((v[t][k]??0)-z*(v[i][k]??0),p);
  }
 }
 return det;
}
const ns=[
 {n:1750329,N:729,m:2,symbol:6,unit:3},
 {n:26040609,N:531441,m:4,symbol:6,unit:6},
 {n:234365481,N:4782969,m:5,symbol:1,unit:4}
];
for(const a of ns){
 let q=1;while(q*7<=a.n)q*=7;
 ck(Math.floor(a.n/q)===a.m&&a.n%a.N===0&&determinantUnit(7,a.m,a.N)===a.unit&&pow(a.unit,3,7)===a.symbol,"exact tame sector unit");
}
const rows=[
 [0,73,3,4,[4],[71]], [0,223,2,35,[183],[12]],
 [1,19,5,10,[9,11],[4,4]],
 [2,13,7,3,[9],[8]], [2,271,3,11,[88],[263]], [2,1459,2,110,[782],[289]]
];
const bp=(a,e,p)=>{let w=1n;while(e){if(e&1n)w=w*a%p;a=a*a%p;e>>=1n;}return w;};
const results=[];
for(const [id,p,e,m,roots,expected] of rows){
 const {n,N}=ns[id],P=BigInt(p),M=P*P;
 ck(p%3===1&&[3,5,6].includes(p%7),"inert 7 residue");
 for(let b=2;b*b<=p;b++)ck(p%b!==0,"prime");
 ck(p**e<=n&&n<p**(e+1)&&Math.floor(n/(p**e))===m,"exact leading digit");
 let H=[1];for(const x of roots)H=shift(H,[MOD(-x,p),1],p);
 ck(mask(N,m,p).join(",")===H.join(","),"complete actual 3-sector mask");
 const k=Math.floor(n/p**(e-1)),got=[];
 for(const z0 of roots){
  const z=bp(BigInt(z0),P,M);let t=0n,x=1n,sum=0n,y=1n;
  for(let j=1n;j<=BigInt(m);j++){x=x*z%M;t=(t+x*bp(j,P*(P-1n)-1n,M))%M;}
  for(let j=1;j<=k;j++){y=y*BigInt(z0)%P;if(j%p)sum=(sum+y*BigInt(pow(j%p,p-2,p)))%P;}
  const v=(t+P*sum)%M;ck(v!==0n&&v%P===0n,"exact sector depth one");got.push(Number(v/P));
 }
 ck(got.join(",")===expected.join(","),"independent first digits");
 results.push({n,p,e,m,roots,depthDigits:got,oddParity:roots.length%2});
}
console.log({units:ns,actualProjected:results});

const secondary=[
 [26479,983,[[2295,3,10006]]],
 [39367,661,[[10447,19683,2490],[11545,19683,22804]]],
 [57097,456,[[44513,9,6077]]],
 [472393,55,[[343516,59049,271673]]],
 [481141,54,[[316491,2187,442736]]],
 [8503057,3,[[5104474,531441,7442973]]]
];
for(const [p,m,rs] of secondary){
 const n=26040609,N=531441,r=n-m*p,P=BigInt(p),M=P*P;
 ck(n===49*N&&p%3===1&&[3,5,6].includes(p%7)&&p<=n&&n<p*p&&Math.floor(n/p)===m,"explicit inert prime alignment");
 for(let j=2;j*j<=p;j++)ck(p%j!==0,"trial primality");
 let H=[1];for(const [z] of rs)H=shift(H,[p-z,1],p);
 ck(mask(N,m,p).join(",")===H.join(","),"complete projected roots");
 ck(p*p+p<Number.MAX_SAFE_INTEGER,"exact modular machine integers");
 const iv=new Uint32Array(p);iv[1]=1;
 for(let k=2;k<p;k++)iv[k]=p-Math.floor(p/k)*iv[p%k]%p;
 const out=[];
 for(const [z,ord,digit] of rs){
  ck(pow(z,ord,p)===1&&pow(z,ord/3,p)!==1&&N%ord===0,"exact order");
  const x=Array(ord).fill(1);for(let k=1;k<ord;k++)x[k]=x[k-1]*z%p;
  let full=0,part=0;
  for(let k=1;k<p;k++){full=(full+x[k%ord]*iv[k])%p;if(k<=r)part=full;}
  const pref=new Uint32Array(65536);let u=0,v=0;
  for(let a=1;a<p;a+=pref.length){
   const l=Math.min(p-a,pref.length);pref[0]=a;
   for(let j=1;j<l;j++)pref[j]=pref[j-1]*(a+j)%p;
   let iv0=pow(pref[l-1],p-2,p),F=0,T=0;
   for(let j=l-1;j>=0;j--){
    const k=a+j,iv=(j?iv0*pref[j-1]%p:iv0),q=x[k%ord]*iv%p;
    iv0=iv0*k%p;F=(F+q)%p;if(k<=r)T=(T+q)%p;
   }
   ck(iv0===1,"batch inverse");u=(u+F)%p;v=(v+T)%p;
  }
  ck(u===full&&v===part,"independent reciprocal fold");
  const W=bp(BigInt(z),P,M);let hi=P,L=0n,w=1n;
  for(let j=1n;j<=BigInt(m);j++){L=(L+w)%P;w=w*BigInt(z)%P;hi=(hi+bp(W,j,M)*bp(j,P*(P-1n)-1n,M))%M;}
  const lo=(BigInt(full)*L+w*BigInt(part))%P;
  const top=(hi+P*lo)%M;ck(top===BigInt(digit)*P,"exact projected depth digit");
  out.push({z,ord,digit});
 }
 console.log({n,p,m,roots:out,oddParity:out.length%2});
}
