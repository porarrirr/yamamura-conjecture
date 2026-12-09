
'use strict';
// Exact controls for the private Taylor-digit and conditioned CRT lemmas.
const ok=(x,l)=>{if(!x)throw Error(l)};
const mod=(a,m)=>(a%m+m)%m;
function pow(a,n,m){let x=1n;for(;n;n>>=1n,a=a*a%m)if(n&1n)x=x*a%m;return x}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
const lcm=(a,b)=>a/gcd(a,b)*b;
function inv(a,m){let x=m,y=mod(a,m),u=0n,v=1n;while(y){const q=x/y;[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}ok(x===1n,'inverse');return mod(u,m)}
function crt(a,m,b,n){return mod(a+m*mod((b-a)*inv(m,n),n),m*n)}
function bin(n,k){let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v}
function ev(f,t){let y=0n;for(let j=f.length-1;j>=0;j--)y=y*t+f[j];return y}
function mul(a,b){const r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return r}
function depth(a,r){if(!a)return Infinity;let j=0;while(a%r===0n){j++;a/=r}return j}
function first(g,r,b,c){
 const a=r**BigInt(b);
 const q=g.map((_,j)=>g.slice(j).reduce((v,t,i)=>v+t*bin(i+j,j)*c**BigInt(i),0n)*a**BigInt(j));
 const l=Math.min(...q.slice(1).map(x=>depth(x,r)));
 return {l,R:l+1,q:q.slice(1).map(x=>x/r**BigInt(l))};
}
let analog=0,distinctImages=0,saturated=0;
const Fs=[[0n,1n],[1n,1n,1n],[1n,-2n,1n],[-27n,27n,-9n,1n],[1n,-4n,6n,-4n,1n]];
for(const r of [11n,13n,17n,19n,23n,29n,31n,37n,41n,43n])for(let b=0;b<=5;b++)
for(const f of Fs){
 const g=mul(f,f),d=g.length-1,a=r**BigInt(b);
 const cs=[0n,1n,2n,3n,r,r+a/2n,a-1n].map(v=>mod(v,a));
 for(const c of new Set(cs)){
  const {l,R,q}=first(g,r,b,c),u=r**BigInt(l),P=r*u;
  ok(b<=l&&l<=b*d&&q.some(x=>x%r!==0n),'Taylor bound');
  if(b&&l===b*d)saturated++;
  const all=new Set(),units=new Set();
  for(let z=0n;z<2n*r;z++){
   const t=c+a*z,delta=mod(ev(g,t)-ev(g,c),P);
   ok(delta%u===0n&&mod(delta/u,r)===mod(z*ev(q,z),r),'direct Taylor identity');
   analog++;
   if(z<r){all.add(String(delta/u));if(gcd(t,r)===1n)units.add(String(delta/u))}
  }
  ok(all.size*d>=Number(r),'full polynomial image');
  if(b===0||c%r!==0n)ok(units.size*d>=Number(r-1n),'unit polynomial image');
  distinctImages++;
 }
}
function prime(n){if(n<2n)return false;for(let j=2n;j*j<=n;j++)if(n%j===0n)return false;return true}
function fs(n){let a=[];for(let i=2n;i<=n;i++)if(n%i===0n){a.push(i);while(n%i===0n)n/=i}return a}
function row(t,{p,o}){const x=mod(t*t,o);return pow(mod(3n*(pow(2n,x,p)+1n),p),(p-1n)/2n,p)===p-1n}
const data=[
 [true,1n,[{r:3n,R:2,p:37n,o:36n},{r:5n,R:2,p:401n,o:200n}]],
 [false,15n,[{r:3n,R:3,p:757n,o:756n},{r:5n,R:3,p:7001n,o:500n}]]
];
let exactOrders=0,baseline=0,pairs=0;
for(const [units,a,rows] of data){
 const B=30n*11n*13n;
 const M0=rows.reduce((m,X)=>lcm(m,X.o/(X.r**BigInt(X.R))),B/15n);
 const M=M0*rows.reduce((m,X)=>m*X.r**BigInt(X.R),1n);
 for(const X of rows){
  const rP=X.r**BigInt(X.R);
  ok(prime(X.p)&&X.o%rP===0n&&X.o%(X.r*rP)!==0n,'full private order power');
  ok(pow(2n,X.o,X.p)===1n&&fs(X.o).every(q=>pow(2n,X.o/q,X.p)!==1n),'order certificate');
  ok(first([0n,0n,1n],X.r,1,a%X.r).R===X.R,'specified Taylor lift');
  exactOrders++;
 }
 const allowed=rows.map(X=>Array.from({length:Number(X.r**BigInt(X.R-1))},(_,i)=>a%X.r+X.r*BigInt(i)));
 for(let t0=0n;t0<M0;t0++)if(t0%(B/15n)===a%(B/15n)&&(!units||gcd(t0,M0)===1n)){
  const masks=rows.map((X,i)=>allowed[i].map(z=>row(crt(t0%(X.o/(X.r**BigInt(X.R))),X.o/(X.r**BigInt(X.R)),z,X.r**BigInt(X.R)),X)));
  const [x,y]=rows, xP=x.r**BigInt(x.R), yP=y.r**BigInt(y.R);
  let no=0;
  for(let i=0;i<allowed[0].length;i++)for(let j=0;j<allowed[1].length;j++){
   const z=crt(t0,M0,crt(allowed[0][i],xP,allowed[1][j],yP),xP*yP);
   ok(z%B===a%B&&(!units||gcd(z,M)===1n),'conditioned reconstruction');
   const d0=row(z,x),d1=row(z,y);
   ok(d0===masks[0][i]&&d1===masks[1][j],'whole sign vs reserved lifts');
   if(!d0&&!d1)no++;pairs++;
  }
  ok(no===masks[0].filter(x=>!x).length*masks[1].filter(x=>!x).length,'independent private lifts');
  baseline++;
 }
}
const test=[0n,0n,1n];
ok(first(test,11n,3,0n).R===7,'deep nonunit and saturated square');
ok(first(mul([1n,-2n,1n],[1n,-2n,1n]),11n,5,1n).R===21,'saturated higher Taylor degree');
console.log(JSON.stringify({analog,distinctImages,saturated,exactOrders,baseline,pairs}));
