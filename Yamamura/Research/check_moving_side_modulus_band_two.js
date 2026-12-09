
'use strict';
// Controls for the conditional CRT and polynomial fibre steps only.
const rows=[{p:2131n,r:5n,Q:71n,b:6n,o:2130n},{p:2213n,r:7n,Q:79n,b:4n,o:2212n}];
const ok=(v,l)=>{if(!v)throw Error(l)};
const mod=(a,p)=>(a%p+p)%p;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
const lcm=(a,b)=>a/gcd(a,b)*b;
function pw(a,n,p){let v=1n;for(;n;n>>=1n,a=a*a%p)if(n&1n)v=v*a%p;return v}
function inv(a,p){let x=p,y=mod(a,p),u=0n,v=1n;while(y){const q=x/y;[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}ok(x===1n,'inverse');return mod(u,p)}
function crt(a,m,b,n){return mod(a+m*mod((b-a)*inv(m,n),n),m*n)}
function prime(n){if(n<2n)return false;for(let j=2n;j*j<=n;j++)if(n%j===0n)return false;return true}
function factors(n){const s=[];for(let j=2n;j<=n;j++)if(n%j===0n){s.push(j);while(n%j===0n)n/=j}return s}
function witness(t,F,{p,o}){const x=F(mod(t,o)),y=pw(2n,mod(x*x,o),p);return pw(mod(3n*(y+1n),p),(p-1n)/2n,p)===p-1n}
const Fs=[[t=>t,1],[t=>t*t+t+1n,2],[t=>3n*t*t*t+2n*t+1n,3]];
for(const a of rows){
 ok(prime(a.p)&&prime(a.r)&&prime(a.Q)&&a.o===a.r*a.Q*a.b,'prime data');
 ok(pw(2n,a.o,a.p)===1n&&factors(a.o).every(q=>pw(2n,a.o/q,a.p)!==1n),'exact orders');
}
ok(rows[0].o%rows[1].r!==0n&&rows[1].o%rows[0].r!==0n,'private factors');
let projections=0,baselines=0,pairs=0;
for(const B of [12n,36n,156n,((1n<<21n)*3n*13n),10n**15n+16n]){
 ok(B%2n===0n&&rows.every(R=>gcd(B,R.r*R.Q)===1n),'side modulus excludes private and large coordinates');
 const M0=rows.reduce((x,R)=>lcm(x,R.Q*R.b),B);
 for(const [F,d] of Fs)for(const a of [1n,7n,13n])for(const units of [false,true]){
  if(units&&gcd(a,B)!==1n)continue;
  for(const R of rows){
   const D=lcm(B,R.b),C=new Map();
   for(let q=units?1n:0n;q<R.Q;q++){
    const t=crt(mod(a,D),D,q,R.Q);
    ok(t%B===a%B&&t%R.Q===q&&t%R.b===a%R.b,'projection');
    const x=F(q),key=mod(x*x,R.Q);
    C.set(key,(C.get(key)??0)+1);projections++;
   }
   ok(Math.max(...C.values())<=2*d,'polynomial fibre bound');
  }
  for(let j=0n;j<61n;j++){
   const s=a+B*j;if(units&&gcd(s,M0)!==1n)continue;
   const bad=rows.map(R=>{
    const A=[];for(let t=units?1n:0n;t<R.r;t++)
     if(!witness(crt(s%(R.o/R.r),R.o/R.r,t,R.r),F,R))A.push(t);
    return A;
   });
   let count=0;
   for(let t=units?1n:0n;t<rows[0].r;t++)for(let u=units?1n:0n;u<rows[1].r;u++){
    const h=crt(t,rows[0].r,u,rows[1].r),x=crt(s%M0,M0,h,35n);
    ok(x%B===a%B&&(!units||gcd(x,35n*M0)===1n),'full input CRT');
    const direct=!witness(x,F,rows[0])&&!witness(x,F,rows[1]);
    ok(direct===(bad[0].includes(t)&&bad[1].includes(u)),'factorized actual sign rows');
    count+=Number(direct);pairs++;
   }
   ok(count===bad[0].length*bad[1].length,'fibre product');baselines++;
  }
 }
}
const badB=2n*rows[0].Q,oldQ=new Set();
for(let j=0n;j<rows[0].Q;j++)oldQ.add(String((1n+badB*j)%rows[0].Q));
ok(oldQ.size===1,'deliberate Q|B countercontrol');
console.log(JSON.stringify({projections,baselines,pairs,badProjectionSize:oldQ.size}));
