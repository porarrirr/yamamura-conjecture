// Exact arithmetic checker for two-prime-square-grid-cancellation.md.
"use strict";
function assert(x,msg){if(!x)throw Error(msg)}
function mod(x,p){return ((x%p)+p)%p}
function pow(x,n,p){let y=1n; x=mod(x,p);for(;n>0n;n>>=1n,x=x*x%p)if(n&1n)y=y*x%p;return y}
function bit(t){let v=mod((1n-pow(-2n,t,11n))*4n,11n); // 3^-1=4
  assert(v!==0n,"unexpected zero");return pow(v,5n,11n)===1n?0:1}
function signs(q,r,a,b){let S=Array.from({length:2*a+1},()=>Array(2*b+1).fill(0));let checks=0;
  for(let i=0;i<=2*a;i++)for(let j=0;j<=2*b;j++){if(i===0&&j===0)continue;
    let v=bit(q**BigInt(i)*r**BigInt(j));
    for(let h=0;h<=i;h++)for(let k=0;k<=j;k++)if(h!==i||k!==j)v^=S[h][k];
    S[i][j]=v;
    if(i&&j){assert(v===1,"mixed sign");checks++}
  }
  let pureQ=0,pureR=0,mixed=0;
  for(let i=1;i<=2*a;i++){pureQ^=S[i][0];for(let j=1;j<=2*b;j++)mixed^=S[i][j]}
  for(let j=1;j<=2*b;j++)pureR^=S[0][j];
  assert(pureQ===a%2 && pureR===b%2 && mixed===0,"block signs");
  assert((pureQ^pureR^mixed)===bit(q**BigInt(2*a)*r**BigInt(2*b)),"full sign");
  return checks;
}
function main(){
  assert([1n,2n,4n,3n].map(bit).join()==="0,1,1,0","table");
  let count=0;
  for(const q of [3n,7n])for(const r of [13n,17n])for(let a=1;a<=8;a++)for(let b=1;b<=8;b++)count+=signs(q,r,a,b);
  const n=3n**2n*7n**8n;let Q=1n,P=1n;while(2n*Q<=n)Q*=2n;while(11n*P<=n)P*=11n;
  assert(n===7203n**2n && 3n*Q<=2n*n && 4n*n<7n*Q,"hard quarter");
  assert(2n*P<=n&&n<3n*P&&bit(n)===1,"band 2 witness");
  signs(3n,7n,1,4);
  console.log("PASS: "+count+" mixed-conductor signs; n="+n+" hard-quarter witness p=11");
}
main();
