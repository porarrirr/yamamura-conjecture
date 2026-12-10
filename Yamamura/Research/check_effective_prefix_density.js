'use strict';
const assert=require('node:assert/strict');
function highest(n,p){let x=1n;while(x*p<=n)x*=p;return x;}
const bit=n=>n.toString(2).length;
function marginB(n,L,H,p,d){
 // L,H are positive integer endpoints, strictly enclosing n.
 assert(L<n&&n<H);
 let [a,b]=n*(n-L)<L*(H-n)?[n-L,L]:[H-n,n];
 if(a>b)a=b;
 const C=2n*BigInt(d)*BigInt(bit(p))*b;
 return (C+a-1n)/a+1n;
}
function box(n,p,J,d){
 const P=highest(n,p), scale=P/p**BigInt(J-1),M=n/scale,Y=highest(n,2n);
 const B=marginB(n,3n*Y/2n,7n*Y/4n,2n,d),C=marginB(n,M*scale,(M+1n)*scale,p,d);
 return [M,B,C,B*C];
}
function v(n,p){let a=0;while(n%p===0n){n/=p;a++}return a;}
function ilog(n,p){let a=0;while(n>=p){n/=p;a++}return a;}
function pw(a,n,p){let z=1n;while(n){if(n&1n)z=z*a%p;a=a*a%p;n>>=1n;}return z;}
function exactMargin(n,L,H,p,d){
 for(let B=1n;B<=1000n;B++)if(n**B>L**B*p**BigInt(d)&&n**B*p**BigInt(d)<H**B)return B;
 throw Error('no small exact box');
}
const n=127n**18n;
const q=box(n,11n,1,1);
const y=highest(n,2n),P=highest(n,11n);
const q0=[exactMargin(n,3n*y/2n,7n*y/4n,2n,1),exactMargin(n,2n*P,3n*P,11n,1)];
console.log('sharp phase grid',q0.map(String),String(q0[0]*q0[1]));
assert.equal(q[0],2n);
assert.equal(q0[0]*q0[1],1274n);
let x=n,A=highest(n,2n),P11=highest(n,11n),hits=0,checked=0;
for(let t=0;t<=5000;t++){
 while(2n*A<=x)A*=2n;
 while(11n*P11<=x)P11*=11n;
 if(6n*A<4n*x&&4n*x<7n*A&&2n*P11<x&&x<3n*P11)hits++;
 x*=127n**4n;checked++;
}
assert(hits>=Math.ceil(checked/1274));console.log({checked,hits});
assert.equal(n%5n,4n);
const nSymbol=(3n*(pw(2n,n,11n)+1n))%11n;
assert.equal(pw(nSymbol,5n,11n),10n);
assert.equal((127n**4n)%5n,1n);
console.log("127",q.map(String),"stride",2,"symbol",String(nSymbol));
const p=36847n,m=15914n;
assert.equal(v(p-1n,3n)+ilog(m-1n,3n),10);
assert.equal(v(p+1n,7n)+ilog(m-1n,7n),6);
for(const [a,b,r,u] of [[130n,102n,14093n,15931n],[869n,36n,8324n,4370n]]){
 const n=3n**(2n*a)*7n**(2n*b);
 const x=box(n,p,2,2);
 assert.equal(x[0],m*p+r);
 assert(a*2n>=10n&&b*2n>=6n);
 assert.equal(pw(u,(p-1n)/2n,p),a===130n?1n:p-1n);
 console.log("inert",String(a),String(b),x.map(String));
}
