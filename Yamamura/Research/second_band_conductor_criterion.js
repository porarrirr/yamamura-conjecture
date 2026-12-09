"use strict";
function check(b,s){if(!b)throw Error(s)}
function pow(x,e,p){let z=1;for(;e;e=Math.floor(e/2),x=x*x%p)if(e%2)z=z*x%p;return z}
function bigPow(x,e,p){let z=1n;for(;e;e>>=1n,x=x*x%p)if(e&1n)z=z*x%p;return z}
function primes(N){
 const a=new Uint8Array(N+1).fill(1);a[0]=a[1]=0;
 for(let i=2;i*i<=N;i++)if(a[i])for(let j=i*i;j<=N;j+=i)a[j]=0;
 return Array.from(a.keys()).filter(i=>a[i]);
}
function order2(p){
 let d=p-1;
 for(let q=2;q*q<=d;q++)if(d%q===0&&primes(q).at(-1)===q)
   while(d%q===0&&pow(2,d/q,p)===1)d/=q;
 // Above uses a dynamic bound, so make a second complete prime-divisor pass.
 for(const q of primes(p-1))if((p-1)%q===0)
   while(d%q===0&&pow(2,d/q,p)===1)d/=q;
 return d;
}
function divides(p,fun){
 let k=0,P=BigInt(p),q=P;
 while(fun(q)===0n){k++;q*=P}
 return k;
}
function lower(a,x){let lo=0,hi=a.length;while(lo<hi){const k=lo+hi>>1;if(a[k]<=x)lo=k+1;else hi=k}return lo}
function verify(last=501){
 const ps=primes(Math.floor(last*last/2));
 let ns=0,pairs=0,sg=0,even=0,witnessed=0,orderControls=0,maxSing=0;
 let rootsWithout=[];
 for(let s=3;s<=last;s+=2){
  const n=s*s,x=n/2,y=n/3;ns++;let got=false,Psing=0;const bins=new Map();
  for(let i=lower(ps,y);i<ps.length&&ps[i]<=x;i++){
   const p=ps[i];if(p<=3)continue;pairs++;
   const t=(pow(2,n,p)+1)%p;
   if(t){
    const a=t*pow(3,p-2,p)%p;
    if(pow(a,(p-1)/2,p)===p-1)got=true;
    continue;
   }
   sg++;Psing++;const o=order2(p),r=o/2;
   check(o%4===2&&n%r===0&&(p-1)%(2*r)===0&&n%p!==0,"order restriction");orderControls++;
   const v=divides(p,q=>(bigPow(2n,BigInt(n),q)+1n)%q);
   const w=divides(p,q=>(bigPow(2n,BigInt(p-1),q)+q-1n)%q);
   check(v===w,"LTE equality");if(v%2===0)even++;
   bins.set(r,(bins.get(r)??1n)*BigInt(p));
  }
  for(const [r,prod] of bins){
   check(((1n<<BigInt(r))+1n)%prod===0n,"singular product");
   check(prod<=3n**BigInt(r),"exponential product bound");
  }
  maxSing=Math.max(maxSing,Psing);
  if(got)witnessed++;else rootsWithout.push(s);
 }
 return {ns,pairs,sg,even,witnessed,orderControls,maxSing,rootsWithout};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(verify(),null,2));
