'use strict';
const assert=require('node:assert/strict');

const mod=(x,p)=>((x%p)+p)%p;
function pow(a,n,p){let z=1;while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2)}return z}
function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
function trim(a){while(a.length&&a.at(-1)===0)a.pop();return a}
function rem(a,b,p){let r=a.slice(),v=pow(b.at(-1),p-2,p);
 for(let i=r.length-b.length;i>=0;i--){const c=r[i+b.length-1]*v%p;if(c)
  for(let j=0;j<b.length;j++)r[i+j]=mod(r[i+j]-c*b[j],p)}return trim(r)}
function res(a,b,p){if(!b.length)return a.length===1?1:0;
  if(a.length===1)return pow(a[0],b.length-1,p);
  if(b.length===1)return pow(b[0],a.length-1,p);
  const s=((a.length-1)*(b.length-1)%2)?-1:1;
  if(a.length<b.length)return mod(s*res(b,a,p),p);
  const r=rem(a,b,p);if(!r.length)return 0;
  return mod(s*pow(b.at(-1),a.length-r.length,p)*res(b,r,p),p)
}

const bm=(x,m)=>(x%m+m)%m;
const derivative=(f,p)=>trim(f.slice(1).map((a,i)=>a*(i+1)%p));
function gcd(a,b,p){while(b.length)[a,b]=[b,rem(a,b,p)];const v=pow(a.at(-1),p-2,p);return a.map(x=>x*v%p)}
function quot(a,b,p){let f=a.slice(),q=Array(a.length-b.length+1).fill(0);
 for(let i=q.length-1;i>=0;i--){q[i]=f[i+b.length-1];for(let j=0;j<b.length;j++)f[i+j]=mod(f[i+j]-q[i]*b[j],p)}
 assert(f.every(x=>!x));return q}
function product(a,b,p){let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return trim(c)}
const chi=(u,p)=>pow(u,(p-1)/2,p)===1?1:-1;
function bgcd(a,b){while(b)[a,b]=[b,a%b];return a}
function dryFactor(S,p){
 const ans=[];
 for(let x=0;x<p&&S.length>1;x++){
  let z=0;for(let j=S.length-1;j>=0;j--)z=(z*x+S[j])%p;
  if(!z){const f=[mod(-x,p),1];ans.push(f);S=quot(S,f,p)}
 }
 if(S.length>1){assert(S.length<=4);ans.push(S)}
 return ans;
}
function liftPrefix(n,f,p,J,M,full=false){
 const P=BigInt(p),Z=P**BigInt(J),d=f.length-1;
 function rr(a){
  a=a.slice();
  for(let i=a.length-1;i>=d;i--){
   const c=bm(a[i],Z);for(let j=0;j<d;j++)a[i-d+j]=bm(a[i-d+j]-c*BigInt(f[j]),Z);
  }
  return Array.from({length:d},(_,i)=>bm(a[i]||0n,Z));
 }
 function times(a,b){
  const c=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return rr(c)
 }
 function pp(a,k){
  let z=rr([1n]);while(k){if(k&1n)z=times(z,a);a=times(a,a);k>>=1n;}return z
 }
 const t=Math.ceil(J/d)*d;
 const xi=pp(rr([0n,1n]),P**BigInt(t));
 assert.equal(pp(xi,n).join(','),rr([1n]).join(','));

 function inverse(a){
   let x=1n,b=a,e=(P-1n)*P**BigInt(J-1)-1n;
   while(e){if(e&1n)x=x*b%Z;b=b*b%Z;e>>=1n;}return x;
 }
 function scalar(k,h){
   let a=BigInt(k),l=0;while(a%P===0n){a/=P;l++;}
   if(l>h)throw Error("wrong highest band");
   return h-l>=J?0n:P**BigInt(h-l)*inverse(a);
 }
 let v=rr([0n]);
 if(full){
   const e=highest(n,p)[1],length=Number(n);
   const eta=pp(xi,P**BigInt((d-((e-J+1)%d))%d));
   for(let i=length;i>=1;i--){v[0]=bm(v[0]+scalar(i,e),Z);v=times(v,eta)}
 }else{
   for(let i=M;i>=1;i--){v[0]=bm(v[0]+scalar(i,J-1),Z);v=times(v,xi)}
 }
 let a=0;while(v.every(c=>c%P===0n)&&a<J){a++;v=v.map(c=>c/P)}
 assert(a>=1&&a<J);
 const unit=res(f,trim(v.map(c=>Number(c%P))),p);
 return {d,a,unit};
}
function highest(n,p){
 let P=1n,e=0;while(P*BigInt(p)<=n){P*=BigInt(p);e++}return [P,e];
}
function add(a,b,p){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>((a[i]||0)+(b[i]||0))%p));}
function polyPair(n,k,p){
 n=BigInt(n);
 let a=[1],A=[],b=rem([0,1],k,p),B=[1];
 while(n){
  if(n%2n){A=add(A,rem(product(a,B,p),k,p),p);a=rem(product(a,b,p),k,p);}
  B=add(B,rem(product(b,B,p),k,p),p);b=rem(product(b,b,p),k,p);n/=2n;
 }
 return [a,A];
}

function transport(n,p,J,full=false){
 const [P,e]=highest(n,p);const m=Number(n/P);
 assert(e>=J&&n%BigInt(p)!==0n&&m>=2);
 const M=Number(n/(P/BigInt(p)**BigInt(J-1)));
 const K=Array.from({length:m},(_,i)=>m*pow(i+1,p-2,p)%p),K2=product(K,K,p);
 const g=polyPair(n,K2,p)[1],S=gcd(K,g,p),d=S.length-1;
 const Q=quot(g,S,p); // Work modulo K; actual G_n/S has this residue.
 const parity=(d%2&&m%2===0)?-1:1;
 const sign=d%2?-1:1;
 let unit=mod(parity*sign*pow(S[0],p-2,p)*pow(pow(m,p-2,p),Number((n-1n-BigInt(d))%BigInt(p-1)),p)*res(K,Q,p),p);
 let v=0;const parts=[];
 for(const f of dryFactor(S,p)){
  const x=liftPrefix(n,f,p,J,M);
  if(full)assert.equal(JSON.stringify(x),JSON.stringify(liftPrefix(n,f,p,J,M,true)));
  parts.push([x.d,x.a,x.unit]);v+=x.d*x.a;unit=unit*x.unit%p;
 }
 assert(unit);
 return {n:n.toString(),p,J,e,m,M,parts,v,unit,sign:chi(unit,p)};
}
const cases=[[13225n,11,3,true],[1281n**2n,13,2,true],[9n*49n**92n,883,2,false]];
for(const [n,p,J,test] of cases)console.log(transport(n,p,J,test));

function orderFix(p,m){
 const K=Array.from({length:m},(_,i)=>m*pow(i+1,p-2,p)%p),K2=product(K,K,p);
 // The extra X-1 in the geometric-sum test raises multiplicity by at most one.
 const F=new Map();
 let e=0, pp=1;while(pp<2*m-1){pp*=p;e++;}F.set(p,e);
 for(let j=1;j<m;j++){
   let a=p**j-1;
   for(let d=2;d*d<=a;d++){let t=0;while(a%d===0){a/=d;t++;}if(t)F.set(d,Math.max(F.get(d)||0,t));}
   if(a>1)F.set(a,Math.max(F.get(a)||0,1));
 }
 let L=1n;for(const[d,t] of F)L*=BigInt(d)**BigInt(t);
 const zero=n=>!polyPair(n,K2,p)[1].length;
 assert(zero(L));
 for(const d of F.keys()){
   const D=BigInt(d);while(L%D===0n&&zero(L/D))L/=D;
 }
 return L;
}
function q3(n){const v=1n<<BigInt(n.toString(2).length-1);return 4n*n>6n*v&&4n*n<7n*v}
function isqrt(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 while(true){const y=(x+n/x)>>1n;if(y>=x)return x;x=y}
}
const templates=[[115n,11,3],[1281n,13,2],[3n*7n**92n,883,2],[127n**9n,11,2]];
let seen=0;
for(const [s0,p,J] of templates){
 const n=s0*s0,a=transport(n,p,J),L=orderFix(p,a.m);
 const T=L*BigInt(p-1)/bgcd(L,BigInt(p-1));
 assert(q3(n)&& (a.v%2!==0||a.sign===-1));
 const P=BigInt(p),M=BigInt(a.M);
 let witness=null;
 for(let e=a.e+1;e<=a.e+80&&!witness;e++){
  const scale=P**BigInt(e-J+1),lo=M*scale,hi=(M+1n)*scale;
  const x=isqrt(lo)+1n,s=x+bm(s0-x,T);
  for(let h=0n;h<3n;h++){
   const u=s+h*T,c=u*u;
   if(c>=hi||!q3(c)||c%P===0n)continue;
   assert.equal(c%T,n%T);
   const b=transport(c,p,J);
   assert.equal(JSON.stringify([b.M,b.parts,b.v,b.unit,b.sign]),JSON.stringify([a.M,a.parts,a.v,a.unit,a.sign]));
   witness={e,digits:c.toString().length,tail:c.toString().slice(-16)};break;
  }
 }
 assert(witness);seen++;
 console.log({p,J,e:a.e,M:a.M,period:String(L),squareRootModulus:String(T),v:a.v,unit:a.unit,witness});
}
assert.equal(seen,4);

const q=127n, a=transport(q**18n,11,2);
let tower=null;
for(let h=10;h<=10000&&!tower;h++){
 const n=q**BigInt(2*h);
 if(!q3(n)||n%110n!==(q**18n)%110n)continue;
 const [P]=highest(n,11);
 if(n/(P/11n)!==26n)continue;
 const b=transport(n,11,2);
 assert.equal(b.unit,a.unit);tower=h;
}
assert.equal(tower,3279);console.log({q127TowerFirstFound:tower});
