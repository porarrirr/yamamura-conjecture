"use strict";
function chk(b,s){if(!b)throw Error(s)}
function abs(a){return a<0n?-a:a}
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function strip(a,b){
  chk(a>0n,"positive input");
  for(let g;(g=gcd(a,b))!==1n;)a/=g;
  return a;
}
function square(a){
  if(a<2n)return true;
  let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));
  for(;;){let y=(x+a/x)>>1n;if(y>=x)return x*x===a;x=y}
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
        chk(t%prev===0n,"Bareiss exact division");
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
  chk(f[d]===1n,"monic modulus");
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
function S(k){
  const out=[[2n],[0n,1n]];
  for(let i=2;i<=k;i++)out.push(linear([0n,...out[i-1]],out[i-2],-1n));
  return out;
}
function input(n){
  let L=1n;
  for(let k=1n;k<=BigInt(n);k++)L=L*k/gcd(L,k);
  const A=Array(n).fill(0n);
  A[0]=L+L/BigInt(n);
  for(let k=1;k<n;k++)A[k]=L/BigInt(k);
  return {L,A};
}
function traceNorms(n,q,A){
  const m=n/q,T=S((n-1)/2),B=[A.reduce((s,a)=>s+a*a,0n)];
  for(let k=1;k<=(n-1)/2;k++){
    let c=0n;
    for(let j=0;j<n;j++)c+=A[j]*A[(j+k)%n];
    linear(B,T[k],c);
  }
  const top=[1n],lo=[1n];
  for(let i=1;i<=(q-1)/2;i++)linear(top,T[i*m],1n);
  for(let i=1;i<=(m-1)/2;i++)linear(lo,T[i],1n);
  return [norm(B,top),norm(B,lo)];
}
function direct(n,q,A){
  const m=n/q,f=Array(n-m+1).fill(0n);
  for(let k=0;k<q;k++)f[k*m]=1n;
  return [norm(A,f),norm(A,Array(m).fill(1n))];
}
function val(a,p){let v=0;while(a%p===0n){a/=p;v++}return v}
function test(list, directLimit=81){
  const rows=[];
  for(const [q,a] of list){
    const n=q**a,{L,A}=input(n),t=Date.now(),[P,I]=traceNorms(n,q,A);
    chk(P>0n&&I>0n,"positive norms");
    const independent=n<=directLimit;
    if(independent){
      const [p,i]=direct(n,q,A);
      chk(p===P&&i===I,"uncompressed exact cross-check");
    }
    const U=strip(P,L),V=strip(I,L),common=gcd(U,V),privateP=strip(U,V),privateI=strip(V,U);
    const primes=[];
    for(let p=BigInt(n+1);p<=200000n;p++){
      if(privateP%p!==0n)continue;
      let prime=true;
      for(let d=2n;d*d<=p;d++)if(p%d===0n){prime=false;break}
      if(prime&&val(privateP,p)%2)primes.push(Number(p));
      if(primes.length>=4)break;
    }
    rows.push({n,q,a,independent,ms:Date.now()-t,gcd:common.toString(),privatePbits:privateP.toString(2).length,
      privateIbits:privateI.toString(2).length,privatePnonSquare:!square(privateP),privateInonSquare:!square(privateI),witnesses:primes});
  }
  return rows;
}
const degrees=[[3,2],[3,3],[3,4],[5,2],[5,3],[7,2],[11,2],[13,2]];
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(test(degrees),null,2));
