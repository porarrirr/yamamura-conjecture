"use strict";
// Exact integer finite arithmetic, Node.js or hosted V8.

const mod=(x,m)=>(x%m+m)%m;
function pow(x,k,m){let r=1;for(;k;k=Math.floor(k/2),x=x*x%m)if(k%2)r=r*x%m;return r}
function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
const trim=a=>{while(a.length&&a.at(-1)===0)a.pop();return a};
function rem(a,b,p){
 a=trim(a.slice());const i=pow(b.at(-1),p-2,p);
 while(a.length>=b.length){const j=a.length-b.length,x=a.at(-1)*i%p;for(let k=0;k<b.length;k++)a[k+j]=mod(a[k+j]-x*b[k],p);trim(a)}return a
}
function gcd(a,b,p){while(b.length)[a,b]=[b,rem(a,b,p)];const u=pow(a.at(-1),p-2,p);return a.map(x=>x*u%p)}
function pm(a,b,p){const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return trim(c)}
function xp(d,H,p){let a=[1],b=[0,1];for(;d;d=Math.floor(d/2),b=rem(pm(b,b,p),H,p))if(d%2)a=rem(pm(a,b,p),H,p);return a}
function pe(A,x,p){let y=0;for(let i=A.length-1;i>=0;i--)y=(y*x+A[i])%p;return y}
const chi=(x,p)=>pow(mod(x,p),(p-1)/2,p)===1?1:mod(x,p)===0?0:-1;
function setup(p){const pp=p*p;
 const inv=Array.from({length:p},(_,i)=>i?pow(i,p*(p-1)-1,pp):0);
 const H=inv.slice(1).map(v=>v%p); // H_(p-1)/X, coefficient order increasing
 const roots=[];for(let r=2;r<p;r++)if(!pe(H,r,p))roots.push(r);
 return {inv,H,roots};
}
function digit(p,e,b,r,inv){const pp=p*p,T=pow(r,p,pp);let h=0,t=0;
 for(let j=1;j<p;j++){const c=pow(T,j,pp)*inv[j]%pp;h=(h+c)%pp;if(j<=b)t=(t+c)%p}
 if(h%p)throw Error('not singular');
 return mod(h/p+t+(e===1?1:0),p);
}

const ok=(x,msg)=>{if(!x)throw Error(msg)};
function divide(a,b,p){
 a=trim(a.slice());const R=a.length-b.length+1,q=Array(Math.max(0,R)).fill(0),u=pow(b.at(-1),p-2,p);
 while(a.length>=b.length){const k=a.length-b.length,v=a.at(-1)*u%p;q[k]=v;for(let i=0;i<b.length;i++)a[k+i]=mod(a[k+i]-v*b[i],p);trim(a)}
 ok(!a.length,'division');return trim(q)
}
function res(a,b,p){
 const m=a.length-1,n=b.length-1,t=(m*n)%2?-1:1;
 if(n===0)return pow(b[0],m,p);if(m<n)return mod(t*res(b,a,p),p);
 const h=rem(a,b,p);if(!h.length)return 0;
 return mod(t*pow(b[n],m-h.length+1,p)*res(b,h,p),p);
}
function orbitCount(T,p){
 const h=T.length-1;if(h===0)return 0;
 const X=rem([0,1],T,p);let y=X,counts=[0];
 for(let k=1;k<=h;k++){
   let a=[1],b=y;
   for(let j=p;j;j=Math.floor(j/2),b=rem(pm(b,b,p),T,p))if(j%2)a=rem(pm(a,b,p),T,p);
   y=a;
   const g=Array(Math.max(y.length,X.length)).fill(0).map((_,i)=>mod((y[i]??0)-(X[i]??0),p));
   let all=gcd(T,trim(g),p).length-1;
   for(let i=1;i<k;i++)if(k%i===0)all-=i*counts[i];
   ok(all>=0&&all%k===0,'Frobenius orbit count');counts.push(all/k);
 }
 ok(counts.reduce((n,v,i)=>n+i*v,0)===h,'orbit coverage');
 return counts.reduce((n,v)=>n+v,0)
}
function result(p,d,H){
 const G=Array(d).fill(1),T=gcd(G,H,p);
 const G0=divide(G,T,p);
 const C=res(G0,[0,...H],p);
 ok(C%p!==0,'complement');
 ok(chi(C,p)===chi(d*pe(T,1,p),p),'deflated trace sign');
 ok(chi(pe(T,1,p),p)===chi(-1,p)**((T.length-1)/2)*(-1)**orbitCount(T,p),'orbit sign');
 return T.length>1
}
let tests=0,singular=0;
for(let p=3;p<=101;p+=2){if(!prime(p))continue;
 const {H}=setup(p);
 for(let d=1;d<=141;d+=2)if(d%p){
  singular+=Number(result(p,d,H));tests++;
 }
}
const invCache=new Map();
function direct(p,e,z,r){
 const pp=p*p,T=pow(r,p,pp), lim=Math.floor(z/p**(e-1));
 if(!invCache.has(p)) invCache.set(p,Array.from({length:pp},(_,i)=>i%p?pow(i,p*(p-1)-1,pp):0));
 const inv=invCache.get(p), power=[1];
 for(let i=1;i<p-1;i++)power.push(power.at(-1)*T%pp);
 let value=e===1?p:0;
 // Omit denominator terms that vanish modulo p², then evaluate the remaining
 // terms at actual index k=p^(e-1)i rather than using the blocked formula.
 for(let i=1;i<=lim;i++){
   const v=i%p===0?0:1,k=p**(e-1)*i,u=v===0?i/p:i;
   const c=power[k%(p-1)]*inv[u]%pp;
   value=(value+(v?p:1)*c)%pp;
 }
 ok(value%p===0,'direct singular');
 return value/p;
}
let pairs=0,directTests=0;
for(let p=3;p<=101;p+=2){if(!prime(p))continue;
 const {inv,roots}=setup(p);
 for(const r of [1,...roots])for(let b=0;b<p;b++){
   const e=3,z=(p-1)*p**e+b*p**(e-1);
   const v=pow(r,p-2,p);
   let L2=0;for(let j=1;j<p;j++)L2=(L2+(inv[j]%p)**2*pow(r,j,p))%p;
   // For a split root a=r and u=r, first-digit inversion defect.
   let tail=0;for(let j=1;j<=b;j++)tail=(tail+(inv[j]%p)*(pow(r,j,p)+r*pow(v,j,p)))%p;
   ok(mod(digit(p,e,b,r,inv)+r*digit(p,e,b,v,inv),p)===mod(tail-L2,p),'pair defect');pairs++;
   ok(digit(p,e,b,r,inv)===direct(p,e,z,r),'direct lift');directTests++;
 }
}
const p=59,e=4,n=704106225,s=26535,b=6;
ok(n===s*s&&s%p!==0&&Math.floor(n/p**(e-1))===(p-1)*p+b,'base band');
const {inv,H,roots}=setup(p);let X=xp(n,H,p);if(!X.length)X=[0];X[0]=mod(X[0]-1,p);
const F=gcd(H,trim(X),p),R=roots.filter(r=>pow(r,n,p)===1);
const D=R.map(r=>digit(p,e,b,r,inv));
ok(JSON.stringify(F)===JSON.stringify([58,49,43,56,1,58,3,16,10,1]),'base gcd');
ok(JSON.stringify(R)===JSON.stringify([4,5,12,15,16,21,45,48])&&F.length===R.length+2,'full splitting');
ok(JSON.stringify(D)===JSON.stringify([3,36,52,43,46,54,44,40]),'base digits');
ok(digit(p,e,b,1,inv)===29,'identity digit');
ok(R.reduce((v,r,i)=>mod(v*(1-r)*D[i],p),1)===10&&chi(10,p)===-1,'unit character');
let first=-1,large=BigInt(n);
for(let j=0;j<19;j++,large*=3481n){
 const k=1n<<BigInt(large.toString(2).length-1);
 if(2n*large>=3n*k&&4n*large<7n*k){first=j;break}
}
ok(first===3&&large===29699576310450015225n,'first hard tower member');
console.log('PASS '+tests+' direct deflated resultants ('+singular+' singular), '+pairs+' inversion checks, '+directTests+' unblocked lift comparisons and the 59 tower.');
