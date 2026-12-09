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

function trial(m,p,a,d,j){
 const n=m*p**a,N=d*p**j,Q=BigInt(p);
 const [A,L]=integerA(n,1);
 let h=0;for(let k=p;k<=m;k*=p)h++;
 const k=a-j+1,K=L/Q**BigInt(h+a);
 let e=p**j;while(e%d!==1)e+=p**j;
 const f=Array(d).fill(1n),W=Array(N).fill(0n);
 for(let i=0;i<=n;i++){W[i%N]+=A[i];W[e*i%N]-=A[i];}
 const g=phi(f,p,j),D=g.length-1;
 const v=valUnit(norm(W,g),Q,K,D);
 const zeroDegree=gcdDegree(f,finiteLogNumerator(p),p);
 const bound=D*(h+2*k)+(d-1)*p**(j-1);
 check(zeroDegree===0?v[0]===bound&&v[1]===1:v[0]>bound,"difference norm");
 if(zeroDegree===0){
   for(const s of [h+2*k,h+2*k+1]){
     const w=W.slice();w[0]+=2n*Q**BigInt(s)*K;
     const u=valUnit(norm(w,g),Q,K,D);
     check(u[0]===Math.min(bound,s*D)&&u[1]===1,"seeded norm");
   }
 }
 return {m,p,a,d,j,n,k,zeroDegree,difference:v,bound,syntheticChecks:zeroDegree===0?2:0};
}
function tests(){
 return [[3,5,2,3,1],[3,5,2,3,2],[5,3,3,5,1],[5,3,3,5,2],[3,11,2,3,1]].map(a=>trial(...a));
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(tests(),null,2));
