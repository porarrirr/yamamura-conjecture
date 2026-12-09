"use strict";
const ok=x=>{if(!x)throw Error("failed");};
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;n=Math.floor(n/2);a=a*a%p;}return r;}
function det(A){const n=A.length,A2=A.map(r=>r.map(BigInt));let s=1n,last=1n;
 for(let k=0;k<n-1;++k){let u=k;while(u<n&&A2[u][k]===0n)++u;
 if(u===n)return 0n;if(u!==k){[A2[k],A2[u]]=[A2[u],A2[k]];s=-s;}
 const pivot=A2[k][k];
 for(let i=k+1;i<n;++i)for(let j=k+1;j<n;++j)A2[i][j]=(A2[i][j]*pivot-A2[i][k]*A2[k][j])/last;
 for(let i=k+1;i<n;++i)A2[i][k]=0n;last=pivot;
 }return s*A2[n-1][n-1];}
function rank(A){const rows=A.map(r=>r.reduce((a,x,j)=>a|((x&1)<<j),0));let k=0;
 for(let j=0;j<A.length;++j){let p=k;while(p<A.length&&!(rows[p]>>j&1))++p;
 if(p<A.length){[rows[p],rows[k]]=[rows[k],rows[p]];for(let i=k+1;i<rows.length;++i)if(rows[i]>>j&1)rows[i]^=rows[k];++k;}}
 return k;}
function periods(q,l){
 const M=(q-1)/l;let g=2;while(pow(g,M,q)===1)++g;
 const G=[];for(let j=0;j<l;++j)G.push(pow(g,M*j,q));
 const C=Array.from({length:l},()=>[]), ix=Array(q).fill(-1);
 for(let x=1;x<q;++x){const i=G.indexOf(pow(x,M,q));ok(i>=0);C[i].push(x);ix[x]=i;}
 const T=Array.from({length:l},()=>Array.from({length:l},()=>Array(l).fill(0)));
 for(let i=0;i<l;++i)for(let j=0;j<l;++j){
  const bins=Array(q).fill(0);
  for(let a of C[i])for(let b of C[j])++bins[(a+b)%q];
  for(let k=0;k<l;++k){
   ok(C[k].every(x=>bins[x]===bins[C[k][0]]));
   T[i][j][k]=bins[C[k][0]]-bins[0];
  }
 }
 return {T,C,ix,g};
}
function mat(c,T){let n=c.length;return Array.from({length:n},(_,row)=>Array.from({length:n},(_,j)=>c.reduce((s,x,i)=>s+x*T[i][j][row],0)));}
function hom(T){
 const n=T.length,out=[];
 for(let a=0;a<(1<<n);++a){const w=Array.from({length:n},(_,i)=>a>>i&1);
  if((w.reduce((s,x)=>s+x,0)&1)!==1)continue;
  if(T.every((row,i)=>row.every((v,j)=>((v.reduce((s,x,k)=>s+x*w[k],0)-w[i]*w[j])&1)===0)))out.push(w);
 }return out;}
function lift(T,w,m){
 const n=w.length;
 for(let a=0;a<(1<<n);++a){
  const v=w.map((x,i)=>x+m*(a>>i&1));
  if((1+v.reduce((s,x)=>s+x,0))%(2*m)!==0)continue;
  if(T.every((row,i)=>row.every((z,j)=>(z.reduce((s,x,k)=>s+x*v[k],0)-v[i]*v[j])%(2*m)===0)))return v;
 }throw Error("no lift");}

const certs=[
 [151,[1,3,3,2,2],3],[241,[4,3,3,3,3],5],[251,[0,-2,-2,1,0],13],
 [571,[0,-1,-2,1,0],21],[641,[1,-2,-2,-3,2],13]
];
const mod=(x,n)=>(x%n+n)%n;
function pop(a){let n=0;for(;a;a>>=1)n+=a&1;return n;}
const rotate=(a,j)=>((a<<j)|(a>>(5-j)))&31;
function act(a,b){let v=0;for(let j=0;j<5;++j)if(b>>j&1)v^=rotate(a,j);return v;}
function val2(n){let k=0;while(n%2===0){n/=2;++k;}return k;}
function hbin(n){const M=1n<<BigInt(n.toString(2).length-1);return 6n*M<=4n*n&&4n*n<7n*M;}
function field(a){return a>=16?a^31:a;}
function prod(a,b){let z=0;for(;b;b>>=1,a=field(a<<1))if(b&1)z^=a;return z;}
const X=2, A=1^X;const sets=[1,A,prod(A,A)].map(x=>Array.from({length:5},(_,i)=>prod(x,field(1<<i))).sort((a,b)=>a-b));
ok(new Set(sets.flat()).size===15);
let fieldRows=0;
for(let e=1;e<32;++e)if(pop(e)%2===0){
 const a=field(e),s=sets.findIndex(x=>x.includes(a));ok(s>=0&&pop(e)===(s===0?4:2));
 for(let c=1;c<16;++c){
  const cI=prod(prod(c,c),prod(c,c)); // inverse rotation: X -> X^4
  ok(sets.findIndex(x=>x.includes(cI))===sets.findIndex(x=>x.includes(c)));
  ok(sets[(s+sets.findIndex(x=>x.includes(c)))%3].includes(prod(a,cI)));++fieldRows;
 }
}
const entries=[];
for(let [q,vec,e] of certs){
 ok(isPrime(q));
 const {T,g,ix}=periods(q,5);
 const nrm=det(mat(vec,T));ok(nrm===2n**BigInt(e)||nrm===-(2n**BigInt(e)));
 const basis=hom(T);ok(basis.length===5);
 let p0=basis[0],m=1;for(let j=0;j<=e;++j){m*=2;if(j>0)p0=lift(T,p0,m/2);}
 const vals=[];
 for(let j=0;j<5;++j){
  const v=(vec.reduce((s,z,i)=>s+z*p0[mod(i-j,5)],0)%m+m)%m;ok(v!==0);vals.push(val2(v));
 }
 ok(vals.reduce((s,x)=>s+x,0)===e);
 const mask=vals.reduce((u,a,i)=>u|((a&1)<<i),0);
 const inv=Array.from({length:31},(_,j)=>j+1).find(z=>act(mask,z)===1);ok(inv);
 const eta=basis[0].reduce((s,_,j)=>s|((basis[0][mod(-j,5)]&1)<<j),0);
 ok(ix[2]===0&&ix[3]!==0);
 const tau=eta^rotate(eta,ix[3]);ok(tau!==0&&pop(tau)%2===0);
 const nList=[];for(let a=1;a<=8;++a){const n=BigInt(q)**BigInt(2*a);if(hbin(n))nList.push([2*a,n.toString()]);}
 entries.push({q,g,vec,norm:nrm.toString(),vals,inv,tau,orbit:sets.findIndex(y=>y.includes(field(tau))),hardPowers:nList});
}

function isPrime(n){if(n<2)return false;for(let d=2;d*d<=n;++d)if(n%d===0)return false;return true;}
const q=641,n=q*q, lower=[], {C,ix}=periods(q,5);let lowerPrimes=0, evals=0;
for(let p=2*q+1;p<n;p+=2*q) if(isPrime(p)){
 ++lowerPrimes; const m=Math.floor(n/p);ok(p*p>n && m<q);
 let z=1;for(let b=2;z===1;++b)z=pow(b,(p-1)/q,p);
 let x=1;const inv=[0,1];
 for(let j=2;j<=m;++j)inv[j]=(p-(Math.floor(p/j)*inv[p%j])%p)%p;
 for(let k=1;k<q;++k){
  x=x*z%p;let v=0;for(let j=m;j>=1;--j)v=(v*x+inv[j])%p;
  if(v===0)lower.push({p,m,k,z,x});++evals;
 }
}

function modPowBig(a,e,m){let v=1n;for(;e;e=e>>1n,a=a*a%m)if(e&1n)v=v*a%m;return v;}
function evalDepth({p,x}){
 const P=BigInt(p),P2=P*P,qB=BigInt(q),z=BigInt(x);
 const defect=(modPowBig(z,qB,P2)-1n)/P;
 const corr=modPowBig(qB*modPowBig(z,qB-1n,P)%P,P-2n,P)*defect%P;
 const lift=(z+(P-corr)%P*P)%P2;
 ok(modPowBig(lift,qB,P2)===1n);
 const A=[0,1];for(let j=2;j<p;++j)A[j]=(p-Math.floor(p/j)*A[p%j]%p)%p;
 let b=0,xp=1,w=P;
 for(let j=1;j<=n;++j){xp=xp*x%p;if(j%p)b=(b+A[j%p]*xp)%p;}
 w+=BigInt(b)*P;
 for(let j=p;j<=n;j+=p)w+=modPowBig(BigInt(j/p),P*(P-1n)-1n,P2)*modPowBig(lift,BigInt(j),P2)%P2;
 return w%P2;
}
let residue=field(3);
for(const row of lower){
 const {p,k,z}=row, v=evalDepth(row);ok(v%BigInt(p)===0n&&v!==0n);
 const xi=C.map(R=>R.reduce((s,x)=>(s+pow(z,x,p))%p,0));
 const coeff=[1,-2,-2,-3,2], character=Array.from({length:5},(_,j)=>{
  const val=mod(coeff.reduce((s,x,i)=>s+x*xi[mod(i+1-j,5)],0),p);
  const u=pow(val,(p-1)/2,p);ok(u===1||u===p-1);return u===p-1?1:0;
 });
 const idx=mod(-ix[k],5),e=field(1<<idx), c=character.reduce((s,x,j)=>s^field(x<<mod(-j,5)),0),term=prod(e,c);
 Object.assign(row,{firstLift:v.toString(),idx,character,term});residue^=term;
}
ok(lowerPrimes===49&&evals===31360&&lower.length===2);
ok(lower[0].p===3847&&lower[0].term===6&&lower[1].p===139739&&lower[1].term===7&&residue===2);
console.log(JSON.stringify({entries,fieldRows,lowerPrimes,evals,lower,residue}));

