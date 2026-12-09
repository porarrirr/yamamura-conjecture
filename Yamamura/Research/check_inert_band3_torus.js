"use strict";
const ck=x=>{if(!x)throw Error("failed");};
const pm=(a,n,p)=>{a=(a%p+p)%p;let v=1;while(n){if(n%2)v=v*a%p;n=Math.floor(n/2);a=a*a%p;}return v;};
const ch=(a,p)=>{const x=pm(a,(p-1)/2,p);return x===p-1?-1:x;};
const pr=p=>{for(let d=2;d*d<=p;++d)if(p%d===0)return false;return p>1;};
let tor=0,fib=0,mom=0,seed=0,cent=0,deg=0,missing=0;
const pairs=[];
for(let p=163;p<5600;p+=156)if(pr(p)){
 ck(ch(3,p)===-1&&ch(-39,p)===-1);
 let q=0;for(let l=2;l<=p+1;++l)if((p+1)%l===0&&pr(l))q=l;
 if(q<=7||((p+1)/q)%q===0)continue;
 const m=(p+1)/q, mod=x=>(x%p+p)%p,A=mod(-3*pm(2,p-2,p)),one=[1,0],alpha=[0,1],
 cj=x=>[mod(x[0]+A*x[1]),mod(-x[1])],
 mul=(x,y)=>[mod(x[0]*y[0]-3*x[1]*y[1]),mod(x[0]*y[1]+x[1]*y[0]+A*x[1]*y[1])],
 norm=x=>mul(x,cj(x))[0],pow=(x,n)=>{let a=one;while(n){if(n%2)a=mul(a,x);x=mul(x,x);n=Math.floor(n/2);}return a;},
 sub=x=>[mod(1-x[0]),mod(-x[1])],inv=x=>{let d=pm(norm(x),p-2,p);return cj(x).map(y=>mod(y*d));};
 const gamma=pow(alpha,(p*p-1)/q);
 if(gamma[0]===1&&gamma[1]===0){++missing;continue;}
 const T=[one];for(let x=0;x<p;++x){const z=[x,p-1];T.push(mul(z,inv(cj(z))));}
 ck(new Set(T.map(x=>x.join())).size===p+1);
 const hist=new Map;
 for(let y of T){ck(norm(y)===1);++tor;const h=pow(y,m).join();hist.set(h,(hist.get(h)??0)+1);}
 const H=[one];for(let j=1;j<q;++j)H.push(mul(H[j-1],gamma));
 ck(hist.size===q&&H.every(y=>hist.get(y.join())===m));fib+=q;
 for(let n of [1,3,9]){
  const w=pow(alpha,n), f=y=>ch(norm(sub(mul(w,y))),p)*ch(norm(sub(alpha)),p);
  ck(ch(norm(w),p)===-1&&H.every(y=>f(y)!==0));
  for(let [u,v] of [[1,4],[1,9],[4,9]]){
   const lhs=H.reduce((s,y,j)=>s+f(H[u*j%q])*f(H[v*j%q]),0);
   const rhs=T.reduce((s,y)=>s+f(pow(y,m*u))*f(pow(y,m*v)),0);
   ck(lhs*m===rhs);++mom;
  }
 }
 for(let s=Math.ceil(Math.sqrt(3*p));s*s<4*p;++s)if(s%2){
  const n=s*s;let a=2,b=mod(-3);for(let i=2;i<=n;++i)[a,b]=[b,mod(-3*b-12*a)];
  const rec=mod((pm(2,n,p)+pm(6,n,p)-b)*pm(11,p-2,p));
  const ns=norm(sub(pow(alpha,n)));ck(ns!==0);
  ck(rec===mod(ns*pm(norm(sub(alpha)),p-2,p)%p*pm(2,n-1,p)));++seed;
 }
 ck(H.slice(1).every(y=>ch(norm(sub(y)),p)===-ch(-1,p)));++deg;
 if(q>174)pairs.push([p,q]);
}
const good=[];
for(let [p,q] of pairs)if(good.every(([r,l])=>q!==l&&(r-1)%q!==0&&(p-1)%l!==0))good.push([p,q]);
for(let [p,q] of good)for(let [r,l] of good)if(q!==l)ck((p-1)%l!==0&&(p+1)%l!==0);
for(let [q,b] of [[7,12],[11,12],[17,18],[19,18]])
 for(let z=0;z<b;++z){
  const row=Array.from({length:q},(_,j)=>((z+j*b)%q+2*z)%q<2+z%3?1:0),num=row.reduce((s,a)=>s+a,0);
  ck(row.reduce((s,a)=>s+num-q*a,0)===0);cent+=q;
 }
console.log(JSON.stringify({tor,fib,mom,seed,cent,deg,missing,privatePool:good.length}));
