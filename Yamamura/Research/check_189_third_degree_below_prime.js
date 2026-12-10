'use strict';
// Strict third-quartile square n=15309² and its actual prime p<n.
const n=234365481n,p=18584749n,z=3165781n,m=n/p,r=n%p,M=p*p;
const check=(b,s)=>{if(!b)throw Error(s);};
const mod=(x,q=p)=>(x%q+q)%q;
const pow=(a,e,q=p)=>{let v=1n;while(e){if(e&1n)v=v*a%q;a=a*a%q;e>>=1n;}return v;};
check(15309n**2n===n&&n>=3n*2n**26n&&n<7n*2n**25n,"strict Q3 square");
for(let q=2n;q*q<=p;q++)check(p%q!==0n,"trial primality");
check(p<=n&&n<p*p&&r!==0n,"one p-digit and squarefree G_n mod p");
check(pow(z,189n)===1n&&pow(z,63n)!==1n&&pow(z,27n)!==1n,"exact order 189");
const H=Array.from({length:Number(m)},(_,i)=>pow(BigInt(i+1),p-2n));
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const rem=(a,b)=>{a=[...a];const d=pow(b.at(-1),p-2n);while(a.length>=b.length){
 let j=a.length-b.length,w=a.at(-1)*d%p;
 for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-w*b[i]);trim(a);
}return a;};
const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0n);
 a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]=mod(c[i+j]+x*y)));return rem(trim(c),H);};
let e=n,x=[0n,1n],y=[1n];
while(e){if(e&1n)y=mul(y,x);x=mul(x,x);e>>=1n;}
y[0]=mod((y[0]??0n)-1n);
let u=H,v=trim(y);
while(v.length)[u,v]=[v,rem(u,v)];
check(u.length===2&&mod(u[0]+z*u[1])===0n,"all-conductor stationary mask is X-z");
check(mod(H.reduce((s,x)=>s+x,0n))===6698424n,"H(1) nonzero");
const P=Number(p),R=Number(r),Z=Number(z),powers=Array(189).fill(1);
for(let i=1;i<189;i++)powers[i]=powers[i-1]*Z%P;
check(P*P+P<Number.MAX_SAFE_INTEGER,"exact integer number arithmetic");
const recur=()=>{
 const inv=new Uint32Array(P);inv[1]=1;
 let full=Z,part=Z;
 for(let k=2;k<P;k++){
  inv[k]=P-Math.floor(P/k)*inv[P%k]%P;
  full=(full+powers[k%189]*inv[k])%P;
  if(k<=R)part=full;
 }
 return [full,part];
};
const split=()=>{
 let full=0,part=0;
 const pre=new Uint32Array(65536);
 for(let t=1;t<P;t+=pre.length){
  const L=Math.min(pre.length,P-t);pre[0]=t;
  for(let i=1;i<L;i++)pre[i]=pre[i-1]*(t+i)%P;
  let v=Number(pow(BigInt(pre[L-1]),p-2n));
  let block=0,pr=0;
  for(let i=L-1;i>=0;i--){
   const x=t+i,iv=i?v*pre[i-1]%P:v,a=iv*powers[x%189]%P;
   v=v*x%P;block=(block+a)%P;if(x<=R)pr=(pr+a)%P;
  }
  check(v===1,"batch inverse check");
  full=(full+block)%P;part=(part+pr)%P;
 }
 return [full,part];
};
const [full,part]=recur(),[f2,t2]=split();
check(full===f2&&part===t2,"independent reciprocal block totals");
let w=1n,small=0n,high=p;
const step=pow(z,p),step2=pow(z,p,M);
for(let b=0n;b<m;b++){
 small=mod(small+w*BigInt(full));w=w*step%p;
 high=mod(high+pow(step2,b+1n,M)*pow(b+1n,p*(p-1n)-1n,M),M);
}
small=mod(small+w*BigInt(part));
const value=mod(high+p*small,M);
check(value!==0n&&value%p===0n,"single root with exact depth one");
let shifted=p;const sz=pow(z+p,p,M);
for(let b=1n;b<=m;b++)shifted=mod(shifted+pow(sz,b,M)*pow(b,p*(p-1n)-1n,M),M);
check(shifted===high,"independent integer representative at precision p²");
check(H.reduce((s,c,i)=>mod(s+c*pow(z,BigInt(i))),0n)===0n,"direct leading root evaluation");
console.log({n:String(n),p:String(p),m:String(m),r:String(r),z:String(z),full,part,high:String(high),lower:String(small),Adivp:String(value/p)});

const gcdpoly=(a,b)=>{while(b.length)[a,b]=[b,rem(a,b)];return a;};
const powX=(a,e)=>{let y=[1n];while(e){if(e&1n)y=mul(y,a);a=mul(a,a);e>>=1n;}return y;};
check(gcdpoly(H,trim(H.slice(1).map((x,i)=>x*BigInt(i+1)%p))).length===1,"H squarefree");
let xp=[0n,1n],degreeCounts=[];
for(let d=1;d<=11;d++){
 xp=powX(xp,p);let diff=xp.slice();while(diff.length<2)diff.push(0n);diff[1]=mod(diff[1]-1n);
 const D=gcdpoly(H,trim(diff)).length-1;
 const lower=degreeCounts.reduce((q,c,i)=>q+(d%(i+1)===0?(i+1)*c:0),0);
 check((D-lower)%d===0&&D>=lower,"field factor counts");degreeCounts.push((D-lower)/d);
}
check(degreeCounts.join(",")==="1,0,0,0,0,0,0,0,0,1,0","one linear and one irreducible degree ten");
check((p**10n-1n)%(p-1n)===0n&&((p**10n-1n)/(p-1n))%3n!==0n&&((p**10n-1n)/(p-1n))%7n!==0n,"no extra 3/7 part in degree ten");
let geom=0n,ww0=1n;
for(let b=0n;b<m;b++){geom=mod(geom+ww0);ww0=ww0*step%p;}
check(high%p===0n,"top root at all leading-digit 12 controls");
const base=Number(mod(high/p-1n+BigInt(full)*geom)),ww=Number(ww0);
const collect=(each)=>{
 const bad1=[],bad2=[];let s=0,d=0;
 const hit=()=>{const a=(base+ww*s)%P;if(a===0)bad2.push(d);if(a===P-1)bad1.push(d);};
 hit();each(iv=>{d++;s=(s+powers[d%189]*iv)%P;hit();});
 check(d===P-1,"complete second-digit scan");return [bad1,bad2];
};
const digitsA=collect(fn=>{
 const iv=new Uint32Array(P);iv[1]=1;fn(1);
 for(let j=2;j<P;j++){iv[j]=P-Math.floor(P/j)*iv[P%j]%P;fn(iv[j]);}
});
const digitsB=collect(fn=>{
 const pre=new Uint32Array(65536),out=new Uint32Array(pre.length);
 for(let t=1;t<P;t+=pre.length){
  const len=Math.min(pre.length,P-t);pre[0]=t;
  for(let j=1;j<len;j++)pre[j]=pre[j-1]*(t+j)%P;
  let v=Number(pow(BigInt(pre[len-1]),p-2n));
  for(let j=len-1;j>=0;j--){out[j]=j? v*pre[j-1]%P:v;v=v*(t+j)%P;}
  check(v===1,"bounded-memory digit inverses");
  for(let j=0;j<len;j++)fn(out[j]);
 }
});
check(JSON.stringify(digitsA)===JSON.stringify(digitsB),"two independent digit scans agree");
check(digitsA[0].length===1&&digitsA[0][0]===4976971&&digitsA[1].length===0,"no exceptional second digit at higher exponents");
check(27n**17n>p*10n**17n,"log p < 17 via e > 27/10");
check(7n*n<(3200n-7n)*(7n*2n**25n-n)&&7n*n<(3200n-7n)*(n-3n*2n**26n),"dyadic return margin");
check(17n*n<(576n-17n)*(13n*p-n)&&17n*n<(576n-17n)*(n-12n*p),"base-p return margin");
check(9n*n>13n*p&&320*576===184320,"grid and positive return e≥2");
console.log({degreeCounts,badSecondDigitsE1:digitsA[0],badSecondDigitsEge2:digitsA[1],base,ww,grid:184320});

const exactHits=[];
let nn=n,pe=1n,kexp=0;
for(let k=0;k<=9286;k++,nn*=9n){
 while(pe*p<=nn){pe*=p;kexp++;}
 if(nn/pe!==12n)continue;
 const bits=nn.toString(2).length,t=1n<<BigInt(bits-1);
 if(2n*nn<3n*t||4n*nn>=7n*t)continue;
 exactHits.push({k,e:kexp,bits,d:Number((nn/(pe/p))%p)});
}
check(exactHits.map(x=>x.k).join(",")==="0,7473,7732,7991,8250,8509,8768,9027,9286","exact first nine family members through k=9286");
console.log({exactHits});
