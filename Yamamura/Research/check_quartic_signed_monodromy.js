"use strict";
function ok(b){if(!b)throw Error("control failed");}
const key=x=>x.join(""), id=[0,1,2,3], t=[1,0,2,3], u=[2,3,0,1];
const mult=(a,b)=>b.map(x=>a[x]), rr=mult(t,u), z=mult(rr,rr);
const R=[id,rr,z,mult(z,rr)], D=[...R,...R.map(x=>mult(x,t))];
ok(new Set(D.map(key)).size===8);
const inv=a=>id.map(x=>a.indexOf(x));
const conj=(a,b)=>mult(mult(a,b),inv(a));
const fix=(a,h)=>key(a)===key(id)||D.some(b=>key(conj(b,a))===key(h));
const parity=a=>{let n=0;for(let i=0;i<4;++i)for(let j=i+1;j<4;++j)if(a[i]>a[j])++n;return n%2;};
for(const [flip,num] of [[0,19],[1,20]]){
 let count=0,space=0;
 for(let a of D)for(let b of D)if((parity(a)^parity(b))===flip){
  ++space;if(fix(a,t)||fix(b,t))++count;
 }
 ok(count===num&&space===32);
}
for(const [c,num] of [[id,5],[z,6]])ok(D.filter(x=>fix(x,t)||fix(mult(x,c),u)).length===num);
ok(D.flatMap(x=>D.map(y=>fix(x,t)||fix(y,t))).filter(Boolean).length===39);
function prime(q){if(q<2)return false;for(let i=2;i*i<=q;++i)if(q%i===0)return false;return true;}
function pow(x,k,q){let n=1;while(k){if(k%2)n=n*x%q;k=Math.floor(k/2);x=x*x%q;}return n;}
function ar(x,q){return (x%q+q)%q;}
function size(f,q){const a=new Set(Array.from({length:q},(_,x)=>ar(f(x),q)));
return [a.size,new Set([...a,...[...a].map(y=>ar(-y,q))]).size];}
function fraccheck(n,q,A,B){ok((B*n-A*q)**2<=(5*B)**2*q);}
function fact(n){let a=1;for(let i=2;i<=n;++i)a*=i;return a;}
function der(n){let a=1,b=0;for(let i=2;i<=n;++i)[a,b]=[b,(i-1)*(a+b)];return b;}
let rows=0, cubicCritRows=0, arithmetic=0, power=0, generic=0, minPrime=0;
for(let q=101;q<=1901;++q)if(prime(q)){
 const x4=x=>pow(x,4,q);
 const sq=x=>x*x%q;
 fraccheck(size(x=>x4(x)+2*sq(x)+3,q)[1],q,39,64);
 fraccheck(size(x=>x4(x)+2*sq(x),q)[1],q,q%4===1?19:20,32);
 fraccheck(size(x=>x4(x)-4*sq(x)+2,q)[1],q,pow(2,(q-1)/2,q)===1?5:6,8);
 fraccheck(size(x=>3*x4(x)-4*pow(x,3,q),q)[0],q,5,8);
 ++cubicCritRows;
 const a=[...new Set(Array.from({length:q},(_,x)=>ar(x4(x)+2*sq(x)+1,q)))].sort((x,y)=>x-y);
 const b=[...new Set(Array.from({length:q},(_,x)=>ar((sq(x)+1)**2,q)))].sort((x,y)=>x-y);
 ok(JSON.stringify(a)===JSON.stringify(b));++power;
 fraccheck(size(x=>x4(x)+1,q)[1],q,q%4===1?7:12,16);
 for(let d of [4,5,6,7,8]){
  const M=fact(d), J=der(d);
  fraccheck(size(x=>pow(x,d,q)+x,q)[0],q,M-J,M);++generic;
 }
 if(q%4===1||pow(2,(q-1)/2,q)===1)++arithmetic;
 ++rows;if(!minPrime)minPrime=q;
}
console.log(JSON.stringify({rows,cubicCritRows,arithmetic,power,generic,minPrime,cosetTables:5}));
