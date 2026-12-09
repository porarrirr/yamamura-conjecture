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

// Polynomials over F_p, low coefficient first.
const mod=(x,p)=>((x%p)+p)%p;
function inv(a,p) {
  let b=p,c=1n,d=0n;
  while(b) {const q=a/b; [a,b]=[b,a%b]; [c,d]=[d,c-q*d];}
  if(a!==1n) throw Error("nonunit");
  return mod(c,p);
}
function trim(a){while(a.length&&a.at(-1)===0n)a.pop();return a;}
function gcdMod(a,b,p) {
  a=trim(a.map(x=>mod(x,p))); b=trim(b.map(x=>mod(x,p)));
  while(b.length) {
    const k=inv(b.at(-1),p);
    while(a.length>=b.length) {
      const d=a.length-b.length, c=mod(a.at(-1)*k,p);
      for(let i=0;i<b.length;i++)a[i+d]=mod(a[i+d]-c*b[i],p);
      trim(a);
    }
    [a,b]=[b,a];
  }
  if(!a.length)return a;
  const k=inv(a.at(-1),p);
  return a.map(x=>mod(k*x,p));
}
function evalMod(a,x,p) {
  let y=0n;
  for(let i=a.length-1;i>=0;i--) y=mod(y*x+a[i],p);
  return y;
}
function prime(n){for(let k=2;k*k<=n;k++)if(n%k===0)return false;return n>=2;}

function multMatrix(f,g) {
  const d=f.length-1;
  const cols=[];
  function reduce(h) {
    for(let k=h.length-1;k>=d;k--) {
      const t=h[k];
      for(let j=0;j<d;j++)h[k-d+j]-=t*f[j];
    }
    h.length=Math.min(d,h.length);
    while(h.length<d)h.push(0n);
    return h;
  }
  for(let i=0,v=reduce(g.slice());i<d;i++,v=reduce([0n,...v]))cols.push(v);
  return cols[0].map((_,j)=>cols.map(v=>v[j]));
}
function certificate(n,p,S,R) {
  if(BigInt(n)%p===0n)return null;
  const d=gcdMod(S,R,p).length-1;
  if(d<=0||d%2===0)return null;
  const p2=p*p,A=multMatrix(S,R).map(row=>row.map(v=>mod(v,p2)));
  const N=A.length;
  let k=0;
  for(;k<N;k++) {
    let u=-1,v=-1;
    for(let i=k;i<N&&u<0;i++)for(let j=k;j<N;j++)if(A[i][j]%p!==0n){u=i;v=j;break;}
    if(u<0)break;
    [A[k],A[u]]=[A[u],A[k]];
    for(const row of A)[row[k],row[v]]=[row[v],row[k]];
    const q=inv(A[k][k],p2);
    for(let i=k+1;i<N;i++) {
      const c=mod(A[i][k]*q,p2);
      for(let j=k+1;j<N;j++)A[i][j]=mod(A[i][j]-c*A[k][j],p2);
      A[i][k]=0n;
    }
  }
  if(N-k!==d)throw Error("gcd and nullity disagree");
  const B=A.slice(k).map(row=>row.slice(k).map(v=>{
    if(v%p!==0n)throw Error("nondivisible block");
    return v/p;
  }));
  const residue=mod(det(B),p);
  return residue===0n?null:{p:Number(p),valuation:d,scaledResidualDet:Number(residue)};
}
function searchRank(maxDegree,maxP) {
  const result=[];
  for(let n=5;n<=maxDegree;n+=4) {
    const [S,R]=realPolys(n);
    let entry=null;
    for(let p=2;p<=maxP;p++) if(prime(p)) {
      entry=certificate(n,BigInt(p),S,R);
      if(entry)break;
    }
    if(entry) {
      let D=original(n,normal(n)), val=0; const p=BigInt(entry.p);
      if(D===0n)throw Error("unexpected zero resultant at "+n);
      while(D%p===0n){D/=p;val++;}
      if(val!==entry.valuation)throw Error("independent valuation mismatch at "+n);
    }
    result.push({n,entry});
  }
  return result;
}

function syntheticRankTests() {
  const n=21,p=43n,p2=p*p,[S]=realPolys(n);
  const d=S.slice(1).map((a,i)=>BigInt(i+1)*a), roots=[];
  for(let r=0n;r<p;r++) if(evalMod(S,r,p)===0n) {
    roots.push(mod(r-p*(evalMod(S,r,p2)/p)*inv(evalMod(d,r,p),p),p2));
  }
  if(roots.length!==10)throw Error("expected ten distinct roots");
  let R=[1n];
  for(const r of roots.slice(0,3)) {
    const a=[0n];addScaled(a,R,-r);addScaled(a,R,1n,1);R=a;
  }
  const bad=R.slice();
  if(certificate(n,p,S,bad)!==null)throw Error("accepted a singular scaled block");
  R[0]+=p;
  const good=certificate(n,p,S,R),N=resMonic(S,R);
  if(good?.valuation!==3||N%(p**3n)!==0n||N%(p**4n)===0n)throw Error("rank-three test failed");
  return {positive:good,singularScaledBlockRejected:true};
}

if(process.argv.includes("--valuation")) {
  console.log(JSON.stringify({synthetic:syntheticRankTests(),cases:searchRank(81,10000)}));
} else {
  console.log(JSON.stringify(replay()));
}
