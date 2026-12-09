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
function audit(n,q,p,w){
  for(let i=2;i*i<=p;i++)check(p%i!==0,"prime modulus");
  check((p-1)%n===0&&pow(w,n,p)===1&&pow(w,n/q,p)!==1,"split order");
  const tab=new Float64Array(n),a=new Float64Array(n),ii=new Float64Array(n+1);
  tab[0]=1;for(let k=1;k<n;k++)tab[k]=w*tab[k-1]%p;
  ii[1]=1;for(let k=2;k<=n;k++)ii[k]=p-(Math.floor(p/k)*ii[p%k])%p;
  a[0]=(1+ii[n])%p;for(let k=1;k<n;k++)a[k]=ii[k];
  // Decimation IN TIME: recurse on disjoint input subsequences.
  function dit(offset,stride,len){
    if(len===1)return [a[offset]];
    const d=len/q,parts=[],out=new Float64Array(len);
    for(let r=0;r<q;r++)parts.push(dit(offset+r*stride,stride*q,d));
    for(let k=0;k<len;k++){
      const j=k%d,t=k*stride;
      let z=parts[0][j];
      for(let r=1;r<q;r++)z+=tab[t*r%n]*parts[r][j];
      out[k]=z%p;
    }
    return out;
  }
  const v=dit(0,1,n),P=BigInt(p),M=P*P,invs=[0n];
  for(let k=1;k<=n;k++){
    const a=BigInt(k),b=BigInt(ii[k]);
    invs[k]=(b*(2n-a*b)%M+M)%M;
    check(a*invs[k]%M===1n,"lifted inverse");
  }
  function horner(x,constant){
    let y=0n,t=BigInt(x);
    for(let k=n;k>=1;k--)y=(y*t+invs[k])%M;
    return (y*t+BigInt(constant))%M;
  }
  for(const k of [0,1,2,3,4,5,6,q,q*q,Math.floor(n/2),n-1])
    check(horner(tab[k],1)%P===BigInt(v[k]),"Horner/DIT");
  const result=[];
  for(const c of [1,0]){
    let unit=1, val=0, zeros=[],byOrder={},one=null;
    for(let k=0;k<n;k++){
      let u=(v[k]+c-1+p)%p, d=n, a=k;
      while(a%q===0&&d>1){a/=q;d/=q}
      const item=byOrder[d]??={valuation:0,unit:1};
      if(u===0){
        const t=horner(tab[k],c);
        check(t%P===0n&&t!==0n,"zero exactly valuation one");
        u=Number(t/P);
        zeros.push({k,d,x:tab[k],u});
        item.valuation++;
        if(k)val++;
      }
      item.unit=item.unit*u%p;if(k)unit=unit*u%p;else one={valuation:zeros.at(-1)?.k===0?1:0,unit:u};
    }
    result.push({c,zeros,byOrder,one,val,unit,normalizedDiscUnit:unit*n%p,
      legendre:pow(unit*n%p,(p-1)/2,p)});
  }
  return result;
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
function directControls(){
  let cases=0,nonzero=0;
  for(const [m,p,a] of [[3,11,1],[3,7,1],[1,3,2],[3,5,2]]){
    const n=m*p**a,P=BigInt(p);
    const [A,L]=integerA(n,1),[B,K]=integerA(m,a===1?p:0);
    for(const f of (m===1?[[-1n,1n]]:[[-1n,1n],[1n,1n,1n]])){
      const [v,u]=valUnit(norm(B,f),P,K,f.length-1);
      for(let j=0;j<=a;j++){
        const g=phi(f,p,j),mult=j?p**j-p**(j-1):1;
        const [vv,uu]=valUnit(norm(A,g),P,L/P**BigInt(a),g.length-1);
        check(vv===mult*v&&uu===pow(u,mult,p),"exact indirect norm");
        cases++;if(vv>0)nonzero++;
      }
    }
  }
  return {cases,nonzero};
}
function run(){
  const r=audit(7**6,7,1411789,531441);
  check(JSON.stringify(r[0].zeros.map(z=>z.k))==="[95197,96537]","collision roots");
  check(r[0].normalizedDiscUnit===249865,"collision unit");
  check(r[1].zeros.length===0&&r[1].normalizedDiscUnit===531163,"harmonic seed");
  return {audit:r,controls:directControls()};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
