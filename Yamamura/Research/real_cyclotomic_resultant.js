"use strict";

// Exact arithmetic Sage-free replay: node Yamamura/Research/real_cyclotomic_resultant.js
const gcd = (a,b) => b === 0n ? a : gcd(b,a%b);
function normal(n) {
  let L = 1n;
  for(let i=1n;i<=BigInt(n);i++) L=L/gcd(L,i)*i;
  return Array.from({length:n+1},(_,k)=>k===0?L:L/BigInt(k));
}
function addScaled(v,f,c,s=0) {
  for(let i=0;i<f.length;i++) v[i+s]=(v[i+s]??0n)+c*f[i];
}
function realPolys(n,a=normal(n)) {
  if(n<3||n%2!==1||!Number.isSafeInteger(n)) throw Error("odd n >= 3 required");
  if(a.length!==n+1) throw Error("expected n+1 coefficients");
  const m=(n-1)/2;
  const w=Array(n).fill(0n);
  for(let i=0;i<=n;i++) for(let j=0;j<=n;j++) {
    w[(n+i-j)%n]+=a[i]*a[j];
  }
  let S=[1n], R=[w[0]], t0=[2n],t1=[0n,1n];
  for(let j=1;j<=m;j++) {
    addScaled(S,t1,1n); addScaled(R,t1,w[j]);
    const t2=[0n]; addScaled(t2,t1,1n,1); addScaled(t2,t0,-1n);
    [t0,t1]=[t1,t2];
  }
  return [S,R];
}
function det(A) {
  let prev=1n, sign=1n;
  for(let i=0;i+1<A.length;i++) {
    let p=i;
    while(p<A.length&&A[p][i]===0n) p++;
    if(p===A.length) return 0n;
    if(p!==i) { [A[i],A[p]]=[A[p],A[i]]; sign=-sign; }
    const pivot=A[i][i];
    for(let j=i+1;j<A.length;j++) {
      for(let k=i+1;k<A.length;k++) {
        const num=pivot*A[j][k]-A[j][i]*A[i][k];
        if(num%prev!==0n) throw Error("nonexact Bareiss division");
        A[j][k]=num/prev;
      }
      A[j][i]=0n;
    }
    prev=pivot;
  }
  return sign*(A.at(-1)?.at(-1)??1n);
}
function resMonic(f,g) {
  const d=f.length-1;
  if(f[d]!==1n) throw Error("monic first argument required");
  function rem(h) {
    for(let k=h.length-1;k>=d;k--) {
      const leading=h[k];
      for(let j=0;j<d;j++) h[k-d+j]-=leading*f[j];
    }
    h.length=Math.min(d,h.length);
    while(h.length<d) h.push(0n);
    return h;
  }
  const cols=[];
  for(let i=0,v=rem(g.slice());i<d;i++,v=rem([0n,...v])) cols.push(v);
  return det(cols[0].map((_,j)=>cols.map(v=>v[j])));
}
function original(n,a) { return resMonic(Array(n).fill(1n),a); }
function compressed(n,a) { return resMonic(...realPolys(n,a)); }
function isSquare(v) {
  if(v<0n) return false;
  if(v<2n) return true;
  let x=1n<<BigInt(Math.ceil(v.toString(2).length/2));
  while(true) { const y=(x+v/x)>>1n; if(y>=x) return x*x===v; x=y; }
}
function replay() {
  let normalized=0, synthetic=0, values={};
  for(let n=3;n<=51;n+=2) {
    const a=normal(n), v=compressed(n,a);
    if(v!==original(n,a)) throw Error("mismatch in normalized degree "+n);
    normalized++;
    if(n%4===1) {
      if(isSquare(BigInt(n)*v)) throw Error("square discriminant at degree "+n);
      if([9,25,49].includes(n)) values[n]=v.toString();
    }
  }
  for(let n=3;n<=21;n+=2) for(let j=0;j<20;j++) {
    const a=Array.from({length:n+1},(_,i)=>BigInt(((i*i+7*j*i+5*j*j+3*i*j*j)%29)-14));
    if(compressed(n,a)!==original(n,a)) throw Error("synthetic mismatch "+n+"/"+j);
    synthetic++;
  }
  // A nontrivial common root forces both resultants to be zero.
  for(let n=3;n<=21;n+=2) {
    const a=Array(n+1).fill(1n); a[n]=0n;
    if(compressed(n,a)!==0n||original(n,a)!==0n) throw Error("zero mismatch "+n);
    synthetic++;
  }
  if(values[9]!==(1531n*3137311n*113564970051005791n).toString()) {
    throw Error("published degree-nine factorization mismatch");
  }
  return {normalized,synthetic,testedNonsquares:[5,9,13,17,21,25,29,33,37,41,45,49],digits:Object.fromEntries(Object.entries(values).map(([k,v])=>[k,v.length]))};
}
console.log(JSON.stringify(replay()));
