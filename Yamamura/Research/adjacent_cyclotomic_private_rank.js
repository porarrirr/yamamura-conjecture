"use strict";
function check(b,s){if(!b)throw Error(s)}
function ordPow(x,k,p){let a=1n;while(k){if(k&1n)a=a*x%p;k>>=1n;x=x*x%p}return a}
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function calc(primes,b){
 let num=1n,den=1n;
 for(let mask=0;mask<2**primes.length;mask++){
   let j=1,v=0;for(let i=0;i<primes.length;i++)if(mask>>i&1){j*=primes[i];v++}
   const a=(1n<<BigInt(b*j))+1n;
   if((primes.length-v)%2)den*=a;else num*=a;
 }
 check(num%den===0n,"cyclotomic integer");return num/den;
}
function isSquare(n){let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)>>1n;if(b>=a)return a*a===n;a=b}}
function gap(primes,b){
 const q=primes[0],p=primes.at(-1),tau=2**primes.length,u=primes.slice(0,-1).reduce((a,b)=>a*b,1);
 const d=(p*p-1)*primes.slice(0,-1).reduce((a,b)=>a*(b-1),1)/2;
 check(b>=p*p*u&&q*(b-2*d-q-2*tau+2)>d+1,"strict exponent bound");
 return {p,q,u,d,b};
}
function run(){
 const out=[];
 for(const ps of [[3,5],[3,7],[3,11],[5,7],[5,11],[7,11],[3,5,7],[3,5,11],[3,7,11]]){
   const p=ps.at(-1),u=ps.slice(0,-1).reduce((a,b)=>a*b,1);
   for(const b of [p*p*u,p*p*u+1]){
    const v=gap(ps,b),P=calc(ps,b),Q=calc(ps,p*b);
    check(!isSquare(P*Q),"exact adjacent product");
    out.push({...v,bits:(P*Q).toString(2).length});
   }
 }
 const p=135433n,t=9n;check(prime(Number(p))&&p%8n===1n,"actual exceptional prime");
 check(ordPow(2n,162n,p)===1n&&ordPow(2n,81n,p)!==1n&&ordPow(2n,54n,p)!==1n,"actual order");
 const s=t*p*p,b=Number(t*t*p*p/3n);
 const actual=gap([3,Number(p)],b);
 return {checks:out.length,maxBits:Math.max(...out.map(v=>v.bits)),actual:{s:String(s),...actual}};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
