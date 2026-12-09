"use strict";
function check(b,s){if(!b)throw Error(s)}
function mod(x,p){return(x%p+p)%p}
function inv(x,m){let a=mod(x,m),b=m,u=1n,v=0n;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}check(a===1n,"inverse");return mod(u,m)}
function pow(x,n,p){let r=1n;for(;n;n>>=1n,x=x*x%p)if(n&1n)r=r*x%p;return r}
function trim(a){while(a.length&&!a.at(-1))a.pop();return a}
function rem(a,f,q){
 const w=a.map(x=>mod(x,q)),d=f.length-1,u=inv(f[d],q);
 for(let i=w.length-1;i>=d;i--){const c=w[i]*u%q;for(let j=0;j<=d;j++)w[i-d+j]=mod(w[i-d+j]-c*f[j],q)}
 return trim(w.slice(0,d));
}
function gcd(a,b,p){a=trim(a.slice());b=trim(b.slice());while(b.length)[a,b]=[b,rem(a,b,p)];const z=inv(a.at(-1),p);return a.map(t=>t*z%p)}
function div(a,b,p){
 const w=a.slice(),d=b.length-1,r=Array(a.length-d).fill(0n);
 for(let i=w.length-1;i>=d;i--){const u=mod(w[i],p);r[i-d]=u;for(let j=0;j<=d;j++)w[i-d+j]=mod(w[i-d+j]-u*b[j],p)}
 check(w.every(x=>x===0n),"exact polynomial quotient");return trim(r);
}
function ring(f,p){
 const reduce=a=>rem(a,f,p);
 const add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0n)+(b[i]??0n),p));
 const scale=(a,c)=>a.map(x=>mod(x*c,p));
 const mul=(a,b)=>{
  if(!a.length||!b.length)return [];
  let w=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)w[i+j]+=a[i]*b[j];
  return reduce(w);
 };
 const pow=(a,n)=>{let r=[1n];for(;n;n>>=1n,a=mul(a,a))if(n&1n)r=mul(r,a);return r};
 return {reduce,add,scale,mul,pow};
}
function order(p,m){let s=p%m,k=1;while(s!==1){s=s*p%m;k++}return k}
function zeroLogProjector(m,p,M){
 const P=BigInt(p),q=P**BigInt(M),G=Array(m).fill(1n),F=ring(G,P),R=ring(G,q);
 const L=Array.from({length:p},(_,i)=>i?inv(BigInt(i),P):0n);
 const J=gcd(G,L,P),x=[0n,1n],S=F.add(F.pow(x,P),F.scale(x,-1n));
 const E=div(J,gcd(J,S,P),P);
 let e=F.add([1n],F.scale(F.pow(E,P**BigInt(order(p,m))-1n),-1n));
 for(let k=1;k<M;k*=2)e=R.mul(R.mul(e,e),R.add([3n],R.scale(e,-2n)));
 check(trim(R.add(R.mul(e,e),R.scale(e,-1n))).length===0,"lifted projector");
 return {E,e,G,R};
}
function smith(f,A,p,M){
 const P=BigInt(p);let q=P**BigInt(M),depth=0,unit=1n,d=f.length-1;
 const X=Array.from({length:d},()=>Array(d).fill(0n)),vals=[];
 const R=ring(f,q);let a=R.reduce(A);
 for(let j=0;j<d;j++){for(let i=0;i<d;i++)X[i][j]=a[i]??0n;a=R.reduce([0n,...a])}
 for(let k=0;k<d;){
  let ri=-1,cj=-1;
  for(let i=k;i<d&&ri<0;i++)for(let j=k;j<d;j++)if(X[i][j]%P){ri=i;cj=j;break}
  if(ri<0){
   if(depth+1>=M){while(k++<d)vals.push(M);return {vals,unit:null}}
   depth++;q/=P;
   for(let i=k;i<d;i++)for(let j=k;j<d;j++)X[i][j]/=P;
   continue;
  }
  if(ri!==k){[X[ri],X[k]]=[X[k],X[ri]];unit=-unit}
  if(cj!==k){for(let i=0;i<d;i++)[X[i][cj],X[i][k]]=[X[i][k],X[i][cj]];unit=-unit}
  const target=X[k][k],u=inv(target,q);unit=mod(unit*target,P);vals.push(depth);
  for(let i=k+1;i<d;i++){const c=X[i][k]*u%q;for(let j=k+1;j<d;j++)X[i][j]=mod(X[i][j]-c*X[k][j],q)}
  k++;
 }
 return {vals,unit:Number(mod(unit,P))};
}
function seed(m,p,b,M,tame){
 const P=BigInt(p),q=P**BigInt(M),n=m*p**b;
 let h=0;for(let i=p;i<=m;i*=p)h++;
 const r=tame?Number(inv(BigInt(p**b),BigInt(m))):0;
 const v=Array(m).fill(0n),a=P**BigInt(h+b);
 for(let k=1;k<=n;k++){
  let j=k,w=1n;while(j%p===0){j/=p;w*=P;}
  const i=k*r%m;v[i]=(v[i]+a/w*inv(BigInt(j),q))%q;
 }
 return v;
}
function testSeed(m,p,M=5){
 const P=BigInt(p);let h=0;for(let i=p;i<=m;i*=p)h++;
 const A=seed(m,p,1,M,true),I=seed(m,p,2,M,false)[0];
 const {G,R,E,e}=zeroLogProjector(m,p,M);
 const all=smith(G,A,p,M),except=smith(G,R.add([1n],R.mul(e,R.add(A,[-1n]))),p,M);
 let t=0,j=I;while(t<M&&j%P===0n){j/=P;t++}
 // Nonidentity precision h+4; identity precision h+4 for b=2.
 if(t===M||all.unit===null||except.unit===null||[...all.vals,t].some(s=>s>=h+4))return {m,p,unresolved:true};
 const W=s=>Math.max(0,Math.floor((s-h-1)/2));
 const parity=(all.vals.reduce((r,s)=>r+s+W(s),0)-except.vals.reduce((r,s)=>r+W(s),0)+Math.max(0,Math.floor((t-h)/2)))%2;
 const unit=mod(BigInt(m%4===1?m:-m)*BigInt(all.unit),P);
 return {m,p,parity,unit:Number(unit),leg:Number(pow(unit,(P-1n)/2n,P)),identity:t,maxTame:Math.max(...all.vals),E:E.length-1};
}

function exactFinite(m,p,a){
 const P=BigInt(p),M=8,n=m*p**a;
 let h=0;for(let j=p;j<=m;j*=p)h++;
 const C=P**BigInt(h+a);
 const {G,R,E,e}=zeroLogProjector(m,p,M);
 const tame=R.add(seed(m,p,a,M,true),[C]);
 const I=(seed(m,p,a,M,false)[0]+C)%(P**BigInt(M));
 let t=0,w=I;check(w!==0n,"identity finite");while(w%P===0n){t++;w/=P;}
 const all=smith(G,tame,p,M),ex=smith(G,R.add([1n],R.mul(e,R.add(tame,[-1n]))),p,M);
 const W=s=>Math.min(a,Math.max(0,Math.floor((s-h-1)/2)));
 check(all.unit!==null&&ex.unit!==null,"tame precision");
 const pred=(all.vals.reduce((r,s)=>r+s+W(s),0)-ex.vals.reduce((r,s)=>r+W(s),0)+Math.min(a,Math.max(0,Math.floor((t-h)/2))))%2;
 const v=seed(n,p,0,M,true);v[0]+=C;
 const full=smith(Array(n).fill(1n),v,p,M);
 const observed=full.vals.reduce((r,s)=>r+s,0)%2;
 check(full.unit===all.unit&&observed===pred,"full degree norm");
 return {m,p,a,n,E:E.length-1,parity:pred,unit:all.unit};
}
function synthetic(){
 const m=9,p=11,M=7,P=11n,{G,R,E,e}=zeroLogProjector(m,p,M);
 check(E.length===3,"quadratic nonsplit sector");
 let r=[];
 for(const [s,t] of [[2,1],[4,1],[5,4],[1,6]]){
  const A=R.add(R.scale(e,2n*P**BigInt(s)),R.scale(R.add([1n],R.scale(e,-1n)),3n*P**BigInt(t)));
  const a=smith(G,A,p,M),b=smith(G,R.add([1n],R.mul(e,R.add(A,[-1n]))),p,M);
  check(a.vals.slice().sort().join()===Array.from({length:8},(_,i)=>i<2?s:t).sort().join(),"synthetic depths");
  check(b.vals.slice().sort().join()===[0,0,0,0,0,0,s,s].join()&&a.unit===Number(4n*3n**6n%P),"synthetic projection and residue");
  r.push({s,t,all:a.vals,excluded:b.vals,unit:a.unit});
 }
 return r;
}

function logZeroSplit(a){
 const m=29,p=59,P=59n,M=7,q=P**7n,n=m*p**a;
 const z=pow(4n,P**6n,q);check(pow(z,29n,q)===1n&&z%P===4n,"tame lift");
 const A=Array(p).fill(0n);let w=1n;
 for(let j=1;j<=n;j++){
  w=w*z%q;let k=j,f=1n;while(k%p===0){k/=p;f*=P}
  const c=w*(P**BigInt(a)/f)%q*inv(BigInt(k),q)%q;
  A[j%p]=(A[j%p]+c)%q;A[0]=mod(A[0]-c,q);
 }
 const N=smith(Array(p).fill(1n),A,p,M);
 const v=N.vals.reduce((s,t)=>s+t,0);
 check(v===2*a*(p-1)+3&&N.unit===1,"independent split zero staircase");
 return {m,p,a,j:1,v,unit:N.unit};
}
function run(){
 const controls=[[3,5,1],[3,5,2],[3,11,1],[7,3,2],[9,11,1],[5,7,1]].map(a=>exactFinite(...a));
 const tests=[[3,11],[29,59],[25,11],[9,11],[9,31],[9,19],[25,37],[81,37],[121,29],[121,31]].map(([m,p])=>testSeed(m,p));
 for(const [m,p,u] of [[9,11,2],[81,37,8],[121,29,12]]) {
  const r=tests.find(x=>x.m===m&&x.p===p);
  check(r.unit===u&&r.parity===0&&r.leg===p-1,"square-tower unit");
 }
 return {controls,synthetic:synthetic(),splitZeros:[1,2].map(logZeroSplit),tests};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
