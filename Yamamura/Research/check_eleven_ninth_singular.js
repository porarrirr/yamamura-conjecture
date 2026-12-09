"use strict";
// Replay with Node.js (also standalone hosted V8); exact small integers and BigInt.

const pb=(a,n,M)=>{let v=1n;for(;n;n>>=1n,a=a*a%M)if(n&1n)v=v*a%M;return v};
function pref(z,k,x,o){
 let v=0n;
 for(let j=0;j<k;j++){
   const r=k-j, Q=11n**BigInt(r), q=11n**BigInt(j);
   let lim=Math.floor(z/11**(k-1-j))%(Number(Q)*o);
   // Alternative Hensel: raise residue to 11^(r-1), valid for order dividing 10.
   const B=pb(BigInt(x),11n**BigInt(r-1),Q);
   let pow=1n,s=0n;
   for(let i=1;i<=lim;i++){pow=pow*B%Q;if(i%11)s=(s+pow*pb(BigInt(i),10n*(Q/11n)-1n,Q))%Q}
   v+=q*s;
 }
 return v%(11n**BigInt(k));
}

const F=[4,5,3,5,10,9],p=11;
function mod(v){return (v%p+p)%p}
function cn(v){return [mod(v),0,0,0,0,0]}
const X=[0,1,0,0,0,0],O=cn(1);
function same(a,b){return a.every((v,i)=>v===b[i])}
function add(a,b){return a.map((v,i)=>mod(v+b[i]))}
function neg(a){return a.map(v=>mod(-v))}
function mul(a,b){const z=Array(11).fill(0);for(let i=0;i<6;i++)for(let j=0;j<6;j++)z[i+j]+=a[i]*b[j];for(let i=10;i>=6;i--)for(let j=0;j<6;j++)z[i-6+j]=mod(z[i-6+j]-z[i]*F[j]);return z.slice(0,6).map(mod)}
function pow(a,n){let z=O;for(;n;n=Math.floor(n/2),a=mul(a,a))if(n%2)z=mul(z,a);return z}
function norm(a){const n=pow(a,(11**6-1)/10);if(n.slice(1).some(Boolean))throw Error('norm');return n[0]}
const order=885780;
function chr(t){return [1,3,4,5,9].includes(mod(t))?1:mod(t)?-1:0}
function q(x){return mod(F.reduce((v,t,i)=>v+t*x**i,x**6))}
function G(x,n){let c=0,v=1;for(let j=0;j<n%5;j++,v=mod(v*x))c=mod(c+v);return c}
const normDen=norm(add(X,neg(O)));
function complement(d){
 const normNum=norm(add(pow(X,d%order),neg(O)));
 if(!normNum)throw Error('unexpected residue singularity');
 const QSign=chr(normNum*normDen);
 if(d%5)return QSign*chr(G(3,d)*G(9,d));
 return QSign*chr(-q(3)*q(9)*8*2);
}
function lc(z,k,x){let t=pref(z,k,x,5);return Number(t);}
function data(n,e,s0){
 const val=(x,k)=>lc(Math.floor(n/11**(e-k+1)),k,x);
 let D=0,U=complement(s0*s0);
 if(s0%5===0){
  for(const x of [9,3]){
   let t=0;for(let k=2;k<=Math.min(4,e+1);k++){t=val(x,k);if(t){D+=k-1;U*=chr(Math.floor(t/11**(k-1)));break;}}
   if(t===0)throw Error('depth');
  }
 }
 return [D,U];
}
function hard(n){const q=2**Math.floor(Math.log2(n));return 3*q<=2*n&&4*n<7*q}

const ok=(c,l)=>{if(!c)throw Error(l)};
const trim=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a};
const u=(x,n)=>Number(pb(BigInt(mod(x)),BigInt(n),11n));
function rem(a,b){
 a=trim(a.slice());const v=u(b.at(-1),9);
 while(a.length>=b.length){const k=a.length-b.length,t=mod(a.at(-1)*v);for(let i=0;i<b.length;i++)a[k+i]=mod(a[k+i]-t*b[i]);trim(a)}return a
}
function div(a,r){let q=Array(a.length-1).fill(0),z=0;for(let i=a.length-1;i>0;i--){z=mod(a[i]+r*z);q[i-1]=z}ok(!mod(a[0]+r*z),'division');return q}
function res(a,b){const m=a.length-1,n=b.length-1,s=(m*n)%2?-1:1;
 if(n===0)return u(b[0],m);if(m<n)return mod(s*res(b,a));
 const h=rem(a,b);return h.length?mod(s*u(b[n],m-h.length+1)*res(b,h)):0
}
const U=[1,6,4,3,9,2,8,7,5],Q=F.concat(1);
ok(JSON.stringify(div(div(U.map(x=>mod(9*x)),3),9))===JSON.stringify(Q),'factorization');
ok(same(pow(X,order),O),'order');let t=order;
for(let j=2;j<=t;j++)if(t%j===0){ok(!same(pow(X,order/j),O),'exact order');while(t%j===0)t/=j}
for(let i=1;i<=3;i++){let a=Q,b=trim(add(pow(X,11**i),neg(X)));while(b.length)[a,b]=[b,rem(a,b)];ok(a.length===1,'irreducibility');}
function direct(n,e,k,x){
 const M=11n**BigInt(k), step=11**Math.max(0,e-k+1);let total=0n;
 for(let i=step;i<=n;i+=step){
  let j=i,v=0;while(j%11===0){j/=11;v++}
  if(e-v>=k)continue;
  const d=e-v, q=11n**BigInt(k-d);
  const B=pb(BigInt(x),11n**BigInt(k-d-1),q);
  total=(total+11n**BigInt(d)*pb(B,BigInt(i),q)*pb(BigInt(j),10n*(q/11n)-1n,q))%M;
 }
 return total;
}
const expected={9:[[105,109],[1159,1203],[]],3:[[],[],[]]};
let prefixes=0;
for(const x of [9,3]){
 let parent=[9];const actual=[];
 for(let k=2;k<=4;k++){
   const children=parent.flatMap(z=>Array.from({length:11},(_,b)=>z*11+b));
   for(const z of children){ok(pref(z,k,x,5)===direct(z,k-1,k,x),'prefix direct');prefixes++}
   parent=children.filter(z=>pref(z,k,x,5)===0n);actual.push(parent);
 }
 ok(JSON.stringify(actual)===JSON.stringify(expected[x]),'prefix tree '+JSON.stringify(actual));
}
let comps=0;
for(let s=3;s<181;s+=2){
 if(s%11===0)continue;
 const d=s*s;let C=Array(d).fill(1);
 if(s%5===0){C=div(C,3);C=div(C,9);}
 ok(chr(res(C,[0,...U]))===complement(d),'complement '+s);comps++;
}
const examples=[[33,2,0,-1],[111,3,0,-1],[115,3,3,1],[365,4,2,-1],[367,4,0,1],[1255,5,2,-1],[1257,5,0,1],[1265,5,3,1],[4015,6,2,-1],[4195,6,3,-1]];
for(const [s,e,D,C] of examples){
 const n=s*s;let s0=s;while(s0%11===0)s0/=11;
 ok(9*11**e<=n&&n<10*11**e,'band');const [a,b]=data(n,e,s0);ok(a===D&&b===C,'example:'+n);
 if(s0%5===0)for(const x of [3,9])for(let k=2;k<=Math.min(e+1,4);k++){
  const z=Math.floor(n/11**(e-k+1));const M=11n**BigInt(k);
  ok((direct(n,e,k,x)+11n**BigInt(e))%M===(pref(z,k,x,5)+11n**BigInt(e))%M,'actual tame digit');
 }
}
console.log('PASS: '+prefixes+' direct prefix comparisons, '+comps+' independent complementary resultants, '+examples.length+' degree controls.');
