
'use strict';
// Node.js / hosted V8. Count incidences twice, then verify finite-field leading gcds.
const N=16000,M=1000;
const table=new Uint8Array(N+1);table.fill(1,2);
for(let p=2;p*p<=N;p++)if(table[p])for(let j=p*p;j<=N;j+=p)table[j]=0;
function ok(s,c){if(!s)throw Error(c)}
function floorRoot(n,k){const K=BigInt(k);let a=BigInt(Math.max(1,Math.floor(Number(n)**(1/k))));while((a+1n)**K<=n)a++;while(a**K>n)a--;return a}
const sqrt=n=>floorRoot(n,2);
const A=[],B=[];
let primeRoots=0;
for(let q=3;q<=N;q+=2)if(table[q]){
 primeRoots++;
 const n=BigInt(q)**2n;
 for(let e=2;2n*3n**BigInt(e)<=n;e++){
   const p=Number(floorRoot(n-1n,e+1)+1n);
   if(p<3||!table[p])continue;
   const P=BigInt(p),u=P**BigInt(e);
   if((P-1n)*u<=n&&n<P*u){ok(p<=M&&p!==q,'range');A.push([q,p,e])}
 }
}
for(let p=3;p<=M;p+=2)if(table[p]){
 const P=BigInt(p);
 for(let e=2,u=P*P;(P-1n)*u<=BigInt(N)**2n;e++,u*=P){
   const l=Number(sqrt((P-1n)*u-1n)+1n),h=Number(sqrt(P*u-1n));
   for(let q=l;q<=Math.min(N,h);q++)if(table[q])B.push([q,p,e]);
 }
}
const cmp=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2];
ok(JSON.stringify(A.sort(cmp))===JSON.stringify(B.sort(cmp)),'two-sided enumeration');
const mod=(x,p)=>(x%p+p)%p;
function power(x,k,p){let r=1;for(;k;k=Math.floor(k/2),x=x*x%p)if(k%2)r=r*x%p;return r}
const trim=a=>{while(a.length&&a.at(-1)===0)a.pop();return a};
function rem(a,b,p){
 a=trim(a.slice());const inv=power(b.at(-1),p-2,p);ok(inv!==0,'leading coefficient');
 while(a.length>=b.length){const j=a.length-b.length,t=a.at(-1)*inv%p;for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-t*b[i],p);trim(a)}return a
}
function mul(a,b,p){
 if(!a.length||!b.length)return [];
 const c=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;
 return trim(c)
}
function active(n,p){
 const H=Array.from({length:p-1},(_,j)=>power(j+1,p-2,p));let a=[1],b=rem([0,1],H,p);
 for(let k=n;k;k=Math.floor(k/2),b=rem(mul(b,b,p),H,p))if(k%2)a=rem(mul(a,b,p),H,p);
 a[0]=mod((a[0]??0)-1,p);
 let f=H,g=trim(a);while(g.length)[f,g]=[g,rem(f,g,p)];
 ok(f.reduce((x,y)=>x+y,0)%p===0,'identity factor present');
 return f.length-2;
}
let orderCandidates=0,gcdReplays=0,actual=0;
for(const [q,p] of A){
 let a=1,okOrder=false;
 for(let f=1;f<=p-2;f++){a=a*p%q;if(a===1){okOrder=true;break}}
 if(okOrder)orderCandidates++;
 if(okOrder||p<=121){
   const g=active(q*q,p);gcdReplays++;
   if(g){ok(okOrder,'order condition');actual++}
 }
}
ok(active(704106225,59)===8,'known composite singular control');
console.log(JSON.stringify({primeRoots,pairs:A.length,orderCandidates,gcdReplays,actual,compositeControl:8}));
