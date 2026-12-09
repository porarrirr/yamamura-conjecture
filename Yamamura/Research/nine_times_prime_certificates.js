"use strict";
function check(b,s){if(!b)throw Error(s)}
function gcd(a,b){a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a}
function pow(a,k,p){let b=1n;while(k){if(k&1n)b=b*a%p;a=a*a%p;k>>=1n;}return b}
function primeSmall(p){
  if(p<2||!Number.isSafeInteger(p))return false;
  for(let i=2;i*i<=p;i++)if(p%i===0)return false;
  return true;
}
function determinant(M){
  let prev=1n,sgn=1n,d=M.length;
  if(!d)return 1n;
  for(let k=0;k<d-1;k++){
    let i=k;while(i<d&&!M[i][k])i++;
    if(i===d)return 0n;
    if(i!==k){[M[i],M[k]]=[M[k],M[i]];sgn=-sgn}
    for(let i=k+1;i<d;i++){
      for(let j=k+1;j<d;j++){
        let t=M[i][j]*M[k][k]-M[i][k]*M[k][j];
        check(t%prev===0n,"Bareiss exact division");
        M[i][j]=t/prev;
      }
      M[i][k]=0n;
    }
    prev=M[k][k];
  }
  return sgn*M[d-1][d-1];
}
function residue(a,f){
  const d=f.length-1,w=a.slice();
  for(let i=w.length-1;i>=d;i--)for(let j=0;j<d;j++)w[i-d+j]-=w[i]*f[j];
  return Array.from({length:d},(_,i)=>w[i]??0n);
}
function norm(a,f){
  const d=f.length-1;
  check(f[d]===1n,"monic modulus");
  if(!d)return 1n;
  const M=Array.from({length:d},()=>[]);
  let v=residue(a,f);
  for(let j=0;j<d;j++){
    for(let i=0;i<d;i++)M[i][j]=v[i];
    const c=v[d-1];
    v=Array.from({length:d},(_,i)=>(i?v[i-1]:0n)-c*f[i]);
  }
  return determinant(M);
}
function linear(a,b,f){
  for(let i=0;i<b.length;i++)a[i]=(a[i]??0n)+f*b[i];
  return a;
}


const Q=98481394090065580021n;
function proveQ(){
  const factors=[2n,2n,3n,3n,3n,3n,5n,7n,1049n,8278766717447n];
  check(factors.reduce((a,b)=>a*b,1n)===Q-1n,"factorization");
  const bases=[];
  for(const p of new Set(factors)){
    check(primeSmall(Number(p)),"factor of Q-1 is prime");
    let a=2n;
    while(a<100n&&(pow(a,Q-1n,Q)!==1n||gcd(pow(a,(Q-1n)/p,Q)-1n,Q)!==1n))a++;
    check(a<100n,"Pocklington base");
    bases.push([String(p),String(a)]);
  }
  return bases;
}
function checkBase(){
  const L=2520n; // lcm(1,...,9)
  const B=Array.from({length:10},(_,i)=>i?L/BigInt(i):0n);
  function reduce(x,y){const d=gcd(x,y);return [x/d,y/d]}
  const [nx,dx]=reduce(norm(B,Array(9).fill(1n)),L**8n);
  const [ny,dy]=reduce(B.reduce((a,b)=>a+b,0n),L);
  check(nx===37n*229n*367n*Q&&dx===2n**24n*3n**16n*5n**8n*7n**8n,"X(9)");
  check(ny===7129n&&dy===2520n,"Y(9)");
  for(const p of [37,229,367,7129])check(primeSmall(p),"explicit exception prime");
  return {X:[String(nx),String(dx)],Y:[String(ny),String(dy)]};
}
function cert(n,p,e,expected){
  check(primeSmall(Number(p)),"witness prime");
  const b=p**BigInt(e),r=n%p;
  check(n%4n===1n&&b<=n&&n<2n*b,"first band");
  check(r===expected&&pow(r,(p-1n)/2n,p)===p-1n,"nonsquare unit");
  check(!Array.from({length:Number(p)},(_,i)=>BigInt(i)**2n%p).includes(r),"square enumeration");
  return [n,p,BigInt(e),b,r].map(String);
}
function run(){
  return {bases:proveQ(),base:checkBase(),certs:[
    cert(45n,23n,1,22n),
    cert(333n,13n,2,8n),
    cert(2061n,41n,2,11n),
    cert(64161n,191n,2,176n),
    cert(9n*Q,11n,20,2n)
  ]};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
