"use strict";
// Reproduce the explicit mod-p^2 singular second-digit criterion.
const mod=(a,m)=>((a%m)+m)%m;
const pow=(a,b,m)=>{let r=1;a=mod(a,m);for(;b;b=Math.floor(b/2),a=a*a%m)if(b%2)r=r*a%m;return r};
const vp=(n,p)=>{let v=0;while(n%p===0){v++;n/=p}return v};
const inv=(a,p,M)=>pow(a,M-M/p-1,M);
function info(n,p){
  let q=p,e=1;while(q*p<=n){q*=p;e++}
  if(n<2*q||n>=3*q||n%p===0||pow(-2,n,p)!==1)return null;
  let r=Math.floor(n/(q/p))-2*p,s=0;
  for(let i=1;i<=r;i++)s=mod(s+pow(-2,i,p)*inv(i,p,p),p);
  let C=mod((e===1?1:0)+3*(pow(3,p-1,p*p)-1)/p+4*s,p);
  return {q,e,r,C}
}
function directEval(n,p,q,e){
  let M=p*p,z=q%M;
  for(let k=1;k<=n;k++){
    let b=vp(k,p);
    if(e-b<2)z=mod(z+pow(p,e-b,M)*inv(k/p**b,p,M)*pow(-2,k,M),M)
  }
  return z
}
function det(n,p,q,e){
  const M=p*p,c=Array(n).fill(0);c[0]=q%M;
  for(let k=1;k<=n;k++){
    let b=vp(k,p);
    if(e-b<2)c[k%n]=mod(c[k%n]+p**(e-b)*inv(k/p**b,p,M),M)
  }
  let A=Array.from({length:n-1},(_,i)=>Array.from({length:n-1},(_,j)=>mod(c[(i-j+n)%n]-c[(n-1-j+n)%n],M)));
  let d=1;
  for(let i=0;i<n-1;i++){
    let j=i;while(j<n-1&&A[j][i]%p===0)j++;
    // If no unit pivot remains, the first column is divisible by p.
    // The eligible matrices have nullity exactly one; a non-final
    // column may require a column swap to find another unit pivot.
    if(j===n-1){
      if(i===n-2)return mod(d*A[i][i],M);
      let h=i+1,k;
      for(;h<n-1;h++){for(k=i;k<n-1;k++)if(A[k][h]%p)break;if(k<n-1)break}
      if(h===n-1)return 0;
      for(k=i;k<n-1;k++)[A[k][i],A[k][h]]=[A[k][h],A[k][i]];
      d=mod(-d,M);j=i;while(j<n-1&&A[j][i]%p===0)j++;
    }
    if(j!==i){[A[j],A[i]]=[A[i],A[j]];d=mod(-d,M)}
    const t=A[i][i];d=d*t%M;const v=inv(t,p,M);
    for(let k=i+1;k<n-1;k++){
      const f=A[k][i]*v%M;
      if(f)for(let h=i+1;h<n-1;h++)A[k][h]=mod(A[k][h]-f*A[i][h],M);
      A[k][i]=0
    }
  }
  return d
}
function main(){
  let checks=0,dc=0,squares=[],zeros=[],examples=[];
  for(let p of [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97])
    for(let n=5;n<=15000;n+=4){
      let z=info(n,p);if(!z)continue;
      let a=directEval(n,p,z.q,z.e);
      if(a!==p*z.C)throw Error(JSON.stringify({n,p,z,a}));
      checks++;
      if(n<=400){
        let d=det(n,p,z.q,z.e);
        if(d%p!==0||(d!==0)!==(z.C!==0))throw Error(JSON.stringify({n,p,z,d}));
        dc++
      }
      if(!z.C&&zeros.length<8)zeros.push({n,p,...z});
      if(Number.isInteger(Math.sqrt(n))&&z.C){
        let q2=2**Math.floor(Math.log2(n));
        if(n>=1.5*q2&&n<1.75*q2)squares.push({n,p,...z});
      }
      if(z.C&&examples.length<6)examples.push({n,p,...z});
    }
  return {checks,dc,zeros,examples,squares}
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(main(),null,2));
