"use strict";
const p=24806759,r=31,Q=400109,o=r*Q;
function ck(a,s){if(!a)throw Error(s);}
function prime(n){for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>=2;}
function pow(a,k){let v=1;for(;k;k=Math.floor(k/2),a=a*a%p)if(k%2)v=v*a%p;return v;}
ck(prime(p)&&prime(r)&&prime(Q)&&p===2*o+1,"primes");
ck(pow(2,o)===1&&pow(2,o/r)!==1&&pow(2,o/Q)!==1,"order");
const g=pow(2,Q),z=pow(2,r),V=[...new Set(Array.from({length:r},(_,i)=>i*i%r))],J=V.length;
const a=V.map(v=>pow(g,v));const leg=new Int8Array(p);leg.fill(-1);leg[0]=0;
for(let j=1;j<=(p-1)/2;j++)leg[j*j%p]=1;
let c=1,bad=0,moment=0;
for(let i=0;i<Q;i++){let w=0;for(const x of a)w+=leg[(3*(1+c*x))%p];moment+=w*w;if(2*Math.abs(w)>J)bad++;c=c*z%p;}
ck(c===1,"coset closes");
let sqrt=Math.ceil(Math.sqrt(p))+1;
// h=1: moment <= 2 Q J + 6 J² (sqrt(p)+1).
ck(moment<=2*Q*J+6*J*J*sqrt,"moment");
const num=4*(2*Q*J+6*J*J*sqrt),den=Q*J*J;
ck(bad*J*J<=num&&num<den,"nonvacuous bound");
console.log(JSON.stringify({p,r,Q,o,J,moment,bad,upper:num/den,actual:bad/Q}));
