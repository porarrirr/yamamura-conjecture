"use strict";
const ok=(x,t)=>{if(!x)throw Error(t??"control");};
const md=(x,p)=>(x%p+p)%p;
function inv(a,p){let x=p,y=md(a,p),u=0,v=1;while(y){const k=Math.floor(x/y);[x,y]=[y,x-k*y];[u,v]=[v,u-k*v];}ok(x===1,"not a unit");return md(u,p);}
const trim=a=>{while(a.length&&a.at(-1)===0)a.pop();return a;};
function div(A,B,p){let a=trim(A.map(x=>md(x,p))),b=trim(B.map(x=>md(x,p)));ok(b.length);
 const q=Array(Math.max(0,a.length-b.length+1)).fill(0),v=inv(b.at(-1),p);
 for(let i=a.length-b.length;i>=0;--i){const z=md(v*a[i+b.length-1],p);q[i]=z;
  for(let j=0;j<b.length;++j)a[i+j]=md(a[i+j]-z*b[j],p);}
 return [trim(q),trim(a)];
}
function gcd(a,b,p){a=trim(a.map(x=>md(x,p)));b=trim(b.map(x=>md(x,p)));
 while(b.length)[a,b]=[b,div(a,b,p)[1]];
 return a.length?a.map(x=>md(x*inv(a.at(-1),p),p)):[];
}
function pow(a,n,p){let b=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)b=b*a%p;return b;}
function prime(p){if(p<2)return false;for(let j=2;j*j<=p;++j)if(p%j===0)return false;return true;}
function igcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function mul(A,B,p){const a=Array(A.length+B.length-1).fill(0);for(let i=0;i<A.length;++i)for(let j=0;j<B.length;++j)a[i+j]=md(a[i+j]+A[i]*B[j],p);return trim(a);}
function add(A,B,p){return trim(Array.from({length:Math.max(A.length,B.length)},(_,i)=>md((A[i]??0)+(B[i]??0),p)));}
function res(A,F,p){const n=A.length-1;if(!n)return 1;const cols=[];
 let r=div(F,A,p)[1];
 for(let i=0;i<n;++i){cols.push(Array.from({length:n},(_,j)=>r[j]??0));r=div([0,...r],A,p)[1];}
 let d=1;
 for(let i=0;i<n;++i){let j=i;while(j<n&&cols[j][i]===0)++j;
 if(j===n)return 0;
 if(i!==j){[cols[i],cols[j]]=[cols[j],cols[i]];d=md(-d,p);}
 const a=cols[i][i],b=inv(a,p);d=d*a%p;
 for(let j=i+1;j<n;++j){const z=cols[j][i]*b%p;for(let k=i+1;k<n;++k)cols[j][k]=md(cols[j][k]-z*cols[i][k],p);}
 }return d;
}
function angular(F,B,p){
 const S=gcd(F,B,p),C=div(B,S,p)[0], r=S.length-1;
 ok(S.length>0&&gcd(S,C,p).length===1);
 const base=res(C,F,p);
 const mod2=p*p, angularAt=L=>{const U=div(F,L,mod2)[1];ok(U.every(u=>u%p===0));return U.map(u=>u/p);};
 const H=angularAt(S),off=S.map((s,i)=>i===r?s:s+p*(1+i%3));
 ok(JSON.stringify(H)===JSON.stringify(angularAt(off)),"lift independence");
 const a=res(S,H,p);
 return {r,unit:a*base%p,S,H};
}
function bigInv(a,p){
 let x=p,y=(a%p+p)%p,u=0n,v=1n;while(y){const k=x/y;[x,y]=[y,x-k*y];[u,v]=[v,u-k*v];}ok(x===1n);return (u%p+p)%p;
}
function direct(n,p,F,v){ // F coefficients exact modulo p^(v+1), independently formed if harmonic.
 const P=BigInt(p),M=P**BigInt(v+1),N=n-1;
 function modB(x){return(x%M+M)%M;}
 const red=a=>{a=a.slice();for(let i=a.length-1;i>=N;--i)if(a[i]){const t=a[i];for(let j=1;j<=N;++j)a[i-j]=modB(a[i-j]-t);}return a.slice(0,N);};
 let a=red(F),matrix=[];
 for(let i=0;i<N;++i){matrix.push(Array.from({length:N},(_,j)=>a[j]??0n));a=red([0n,...a]);}
 let det=1n;
 function val(a){if(a===0n)return v+1;let k=0;while(a%P===0n){++k;a/=P;}return k;}
 for(let i=0;i<N;++i){
  let t=i;for(let j=i+1;j<N;++j)if(val(matrix[j][i])<val(matrix[t][i]))t=j;
  if(t!==i){[matrix[t],matrix[i]]=[matrix[i],matrix[t]];det=modB(-det);}
  const a=matrix[i][i];if(a===0n)return [v+1,0];det=modB(det*a);
  const B=P**BigInt(val(a)),g=bigInv(a/B,M/B);
  for(let j=i+1;j<N;++j){const b=(matrix[j][i]/B)*g%(M/B);for(let k=i+1;k<N;++k)matrix[j][k]=modB(matrix[j][k]-b*matrix[i][k]);}
 }
 const e=val(det);return[e,Number(det/P**BigInt(e)%P)];
}
function fibers(n,p,F){
 const d=igcd(n,p-1),t=n/d;let R=1,i=1;
 if(d>1)for(i=2;;++i){R=pow(i,(p-1)/d,p);
  let z=R,k=1;while(z!==1){z=z*R%p;++k;}if(k===d)break;}
 let zz=1,total=0,unit=1,active=[];
 for(let j=0;j<d;++j){
  let f;
  if(j===0)f=Array(t).fill(1);else {f=Array(t+1).fill(0);f[t]=1;f[0]=p-zz;}
  const out=angular(F,f,p);
  if(out.r)active.push({j,...out});
  total+=out.r;unit=unit*out.unit%p;zz=zz*R%p;
 }
 return {d,t,total,unit,active};
}
const hits=[],mixed=[];
for(const s of [3,5,7,9,11,13,15]){const n=s*s;
 for(let p=n+1;p<=2*n+36;++p)if(prime(p)&&n/igcd(n,p-1)<=25){
  const F=Array.from({length:n+1},(_,j)=>j?inv(j,p*p):1),o=fibers(n,p,F);
  if(!o.unit||!o.total)continue;
  if(o.total>0&&n<70){
   const M=BigInt(p)**BigInt(o.total+1);
   const a=direct(n,p,Array.from({length:n+1},(_,j)=>j?bigInv(BigInt(j),M):1n),o.total);
   ok(a[0]===o.total&&a[1]===o.unit,"independent full norm");hits.push({n,p,...o});
  }
  if(o.t>1&&o.active.some(z=>z.r>1))mixed.push({n,p,...o});
 }}
const p=31,n=25,S=[p-2,0,0,0,0,1];ok(pow(2,5,p)===1&&2!==1);
const F=add(mul(S,S,p*p),[p, p],p*p);
const synth=fibers(n,p,F);ok(synth.total===5&&synth.unit!==0,"synthetic inert-five");
const a=direct(n,p,F.map(BigInt),synth.total);
ok(a[0]===synth.total&&a[1]===synth.unit);

const shifts={asym:[0,0,0],constant:[0,0,0],irreducible:[0,0,0]};
function sign(u){if(!u)return 0;return pow(u,(p-1)/2,p)===1?1:-1;}
const B=Array(n).fill(1),harm=Array.from({length:n+1},(_,j)=>j?inv(j,p*p):1);
const split=[8,25,1], equal=add(mul(split,split,p*p),[p*7],p*p);
for(let t=0;t<p;++t){
 for(const [name,Poly] of [["asym",harm],["constant",equal],["irreducible",F]]){
  const a=fibers(n,p,add(Poly,[p*t],p*p)),e=sign(a.unit);++shifts[name][e+1];
  if(name==="asym")ok(e===sign(md((t+10)*(t+6),p)));
 }
}
ok(JSON.stringify(shifts.asym)===JSON.stringify([15,2,14]));
ok(shifts.constant[1]===1&&(shifts.constant[0]===0||shifts.constant[2]===0));
ok(shifts.irreducible[1]===0);

let cubicNorms=0;
for(let q of [31,43,53,73])for(let z of [1,2,7])for(let A of [0,1,7])for(let B of [0,2,5])for(let C of [0,3,9]){
 const ref=res([q-z,0,0,1],[A,B,C],q);
 const v=md(A**3+z*B**3+z*z*C**3-3*z*A*B*C,q);
 ok(v===ref);++cubicNorms;
}
console.log(JSON.stringify({hits,mixed,synth,shifts,cubicNorms}));


