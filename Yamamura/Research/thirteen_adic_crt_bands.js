'use strict';
const assert = require('node:assert/strict');
const p=13, mod=x=>((x%p)+p)%p;
const gcd=(a,b)=>b?gcd(b,a%b):a, lcm=(a,b)=>a/gcd(a,b)*b;
const configs={9:[[-2,0,4,1],[2,1,-4,-3,2,1]],11:[[-6,-6,3,-2,1],[-4,2,-1,-2,5,-6,1]]};
function mul(a,b){const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return c;}
function field(f){
 const d=f.length-1,N=p**d, top=N/p;
 function step(v,c){let h=Math.floor(v/top),prev=0,out=0,w=1;for(let i=0;i<d;i++){let z=v%p;v=Math.floor(v/p);out+=mod(prev+c*z-h*f[i])*w;w*=p;prev=z;}return out;}
 let chi, gen=-1;
 for(let c=0;c<p;c++){let a=1,k=0;do{a=step(a,c);k++;}while(a!==1&&a!==0&&k<N);if(k===N-1&&a===1){gen=c;break;}}
 assert(gen>=0,'No full generator orbit');
 chi=new Int8Array(N);let a=1;for(let k=0;k<N-1;k++){assert.equal(chi[a],0);chi[a]=k%2?-1:1;a=step(a,gen);}assert.equal(a,1);assert.equal(chi[0],0);
 const powers=[];a=1;do{powers.push(a);a=step(a,0);assert(powers.length<N);}while(a!==1);
 const order=powers.length,period=lcm(2,order), sub1=v=>v%p?v-1:v+p-1;
 const denom=chi[sub1(p)];assert(denom!==0);
 return {order,period,gen,character:s=>chi[sub1(powers[(s*s)%order])]*denom};
}
function count(m){const fs=configs[m];let prod=[0,1];for(const f of fs)prod=mul(prod,f);for(let k=1;k<=m;k++)assert.equal(mod(prod[k]*k),m); // monic normalization H_m = prod/m
 const [a,b]=fs.map(field),g=gcd(a.period,b.period),M=lcm(a.period,b.period);
 function hist(F){const h=Array.from({length:g},()=>[0,0,0]);for(let s=1;s<F.period;s+=2)h[s%g][F.character(s)+1]++;return h;}
 const A=hist(a),B=hist(b),C=[0,0,0];for(let r=0;r<g;r++)for(let i=0;i<3;i++)for(let j=0;j<3;j++)C[(i-1)*(j-1)+1]+=A[r][i]*B[r][j];assert.equal(C.reduce((x,y)=>x+y),M/2);
 console.log(JSON.stringify({m,orders:[a.order,b.order],generators:[a.gen,b.gen],periods:[a.period,b.period],g,M,negative:C[0],zero:C[1],positive:C[2]}));return {a,b,M,C};}
function pow(x,n){let a=1;while(n){if(n%2)a=mod(a*x);x=mod(x*x);n=Math.floor(n/2);}return a;}
function trim(f){while(f.length&&f[f.length-1]===0)f.pop();return f;}
function resultant(a,b){let v=1;while(b.length>1){const A=a.length-1,B=b.length-1,lc=b[B],iv=pow(lc,11);let r=a.slice();for(let i=A;i>=B;i--){const t=mod(r[i]*iv);if(t)for(let j=0;j<=B;j++)r[i-B+j]=mod(r[i-B+j]-t*b[j]);}trim(r);if(!r.length)return 0;v=mod(v*((A*B)%2?-1:1)*pow(lc,A-r.length+1));a=b;b=r;}return b.length?mod(v*pow(b[0],a.length-1)):0;}
let checks=0;for(const m of [9,11]){const {a,b}=count(m);for(let s=3;s<=75;s+=2){let n=s*s,q=1;while(q*p<=n)q*=p;if(q===1||Math.floor(n/q)!==m)continue;const A=Array(n+1).fill(0);for(let i=1;i<=m;i++)A[q*i]=pow(i,11);const r=resultant(Array(n).fill(1),trim(A));const ch=r===0?0:pow(r,6)===1?1:-1;assert.equal(ch,a.character(s)*b.character(s));checks++;}}
console.log('direct normalized resultants:',checks);
