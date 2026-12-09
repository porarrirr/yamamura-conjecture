"use strict";
function check(ok,m){if(!ok)throw Error(m)}
function gcd(a,b){a=a<0n?-a:a;while(b)[a,b]=[b,a%b];return a}
function inv(a,p){
  let b=p,u=1n,v=0n;
  while(b){const t=a/b;[a,b]=[b,a-t*b];[u,v]=[v,u-t*v]}
  check(a===1n,"inverse");return (u%p+p)%p;
}
function pow(a,k,p){
  let b=1;
  while(k){if(k%2)b=b*a%p;a=a*a%p;k=Math.floor(k/2)}
  return b;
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

function phi(base,p,j){
  if(!j)return base;
  const sub=(f,k)=>{
    const z=Array((f.length-1)*k+1).fill(0n);f.forEach((a,i)=>z[i*k]=a);return z;
  };
  const a=sub(base,p**j),b=sub(base,p**(j-1)),D=b.length-1,o=Array(a.length-D).fill(0n);
  for(let i=a.length-1;i>=D;i--){
    o[i-D]=a[i];
    for(let k=0;k<=D;k++)a[i-D+k]-=o[i-D]*b[k];
  }
  check(a.every(x=>!x),"cyclotomic division");return o;
}
function integerA(n,c){
  let L=1n;for(let k=1n;k<=BigInt(n);k++)L=L*k/gcd(L,k);
  return [Array.from({length:n+1},(_,i)=>i?L/BigInt(i):BigInt(c)*L),L];
}
function valUnit(x,p,scale,k){
  let v=0;
  check(x!==0n,"nonzero norm");
  while(x%p===0n){x/=p;v++}
  let a=(x%p+p)%p,b=inv(scale%p,p);
  for(let i=0;i<k;i++)a=a*b%p;
  return [v,Number(a)];
}

function finiteLogNumerator(p){
  const P=BigInt(p),L=Array(p).fill(0);
  for(let k=1;k<p;k++){
    let coefficient=1n,u=inv(BigInt(k),P);
    for(let i=0;i<=k;i++){
      L[p-1-i]=(L[p-1-i]+Number((i%2?-1n:1n)*coefficient*u%P)+p)%p;
      if(i<k)coefficient=coefficient*BigInt(k-i)/BigInt(i+1);
    }
  }
  return L;
}
function gcdDegree(f,l,p){
  const P=BigInt(p),mod=x=>(x%p+p)%p;
  const trim=a=>{while(a.length&&a.at(-1)===0)a.pop();return a};
  function rem(a,b){
    const r=a.slice(),u=Number(inv(BigInt(b.at(-1)),P));
    for(let i=r.length-1;i>=b.length-1;i--){
      const c=r[i]*u%p;
      for(let j=0;j<b.length;j++)r[i-b.length+1+j]=mod(r[i-b.length+1+j]-c*b[j]);
    }
    return trim(r);
  }
  let a=f.map(Number),b=rem(l,a);
  while(b.length)[a,b]=[b,rem(a,b)];
  return a.length-1;
}
function trial(m,p,d){
 const n=m*p,N=d*p,Q=BigInt(p);
 const [A,L]=integerA(n,1);
 let h=0;for(let k=p;k<=m;k*=p)h++;
 let e=p;while(e%d!==1%d)e+=p;
 const f=d===1?[-1n,1n]:Array(d).fill(1n),W=Array(N).fill(0n);
 for(let k=0;k<=n;k++){W[k%N]+=A[k];W[e*k%N]-=A[k];}
 const g=phi(f,p,1),v=valUnit(norm(W,g),Q,L/Q**BigInt(h+1),g.length-1);
 const zeroDegree=d===1?0:gcdDegree(f,finiteLogNumerator(p),p);
 const min=d===1?(h+1)*(p-1)+1:(d-1)*((h+2)*(p-1)+1);
 check(zeroDegree===0?v[0]===min:v[0]>=min+zeroDegree,"first-term valuation mismatch");
 return {m,p,d,n,zeroDegree,observed:v[0],min};
}
function tests(){
 return [[1,3,1],[3,5,1],[3,5,3],[5,3,5],[3,7,3],[5,7,5],
         [7,3,7],[9,7,3],[3,13,3],[5,11,5],[5,13,5],[7,11,7],[3,11,3],[3,11,1]].map(a=>trial(...a));
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(tests(),null,2));
