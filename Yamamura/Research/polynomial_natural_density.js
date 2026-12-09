// Exact finite-field replay; run: node Yamamura/Research/polynomial_natural_density.js
// No external packages. Bounds use ceil(sqrt(p)); all integer products below 2^53.
function replay() {
  const assert=(v,msg)=>{if(!v)throw Error(msg)};
  const mod=(x,p)=>((x%p)+p)%p;
  function pow(a,b,p){let z=1;for(a=mod(a,p);b;b=Math.floor(b/2),a=a*a%p)if(b%2)z=z*a%p;return z}
  const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
  function factors(n){let f=[];for(let i=2;i*i<=n;i++)if(n%i===0){f.push(i);while(n%i===0)n/=i}if(n>1)f.push(n);return f}
  function ord(p){let d=p-1;for(const r of factors(d))while(d%r===0&&pow(2,d/r,p)===1)d/=r;return d}
  function value(P,x,p){return P.reduceRight((v,a)=>mod(v*x+a,p),0)}
  const polys=[[0,1],[0,0,1],[1,1,0,1],[-2,0,3,0,1],[1,0,0,0,0,2]];
  let cases=0, moments=0, signChecks=0, pushChecks=0, resultants=0;
  for(let p=101;p<=100000&&cases<20;p+=2) {
    if(!prime(p))continue;
    const d=ord(p), q=factors(d).at(-1);
    if(!q||q<=Math.pow(p,.55))continue;
    const ell=factors(d).find(l=>l>=23&&l!==q&&(p-1)%(l*l)!==0);
    if(!ell)continue;
    const h=pow(2,d/q,p),g=pow(2,d/ell,p);
    assert(h!==1&&pow(h,q,p)===1&&g!==1&&pow(g,ell,p)===1,"orders");
    let chi=new Int8Array(p).fill(-1);chi[0]=0;
    for(let x=1;x<p;x++)chi[x*x%p]=1;
    const H=Array.from({length:q},(_,j)=>pow(h,j,p));
    for(const P of polys){
      const D=P.length-1;
      const roots=Array.from({length:ell},(_,t)=>pow(g,value(P,t,ell),p));
      const freq=new Map();for(const r of roots)freq.set(r,(freq.get(r)||0)+1);
      assert(Math.max(...freq.values())<=D,"fiber bound");
      for(const u of [1,2,3]){
        let sumsq=0,bad=0;const badset=new Set();
        for(const x of H){
          const c=u*x%p;
          let S=0,Z=0,pos=0,neg=0;
          for(const r of roots){const s=chi[mod(3*(c*r%p+1),p)];S+=s;Z+=s===0;pos+=s===1;neg+=s===-1}
          assert(Z<=D,"zero bound");
          sumsq+=S*S;
          if(4*Math.abs(S)>ell){bad++;badset.add(c)}
          else {assert(4*pos>=ell&&4*neg>=ell,"both signs");signChecks++}
        }
        assert(sumsq<=q*ell*D+ell*ell*(2*Math.ceil(Math.sqrt(p))+1),"coset moment");
        assert(bad*ell*ell<=16*sumsq,"Markov");
        let pulls=0;
        for(let t=0;t<q;t++)if(badset.has(u*pow(h,value(P,t,q),p)%p))pulls++;
        assert(pulls<=D*bad,"Q-fiber pullback");
        moments++;pushChecks++;
      }
    }
    cases++;
  }
  // Independent Euclidean resultants of full reduced polynomials, not compressed products.
  function trim(a){while(a.length&&a.at(-1)===0)a.pop();return a}
  function rem(a,b,p){a=a.slice();let inv=pow(b.at(-1),p-2,p);while(a.length>=b.length){let k=a.length-b.length,c=a.at(-1)*inv%p;for(let j=0;j<b.length;j++)a[k+j]=mod(a[k+j]-c*b[j],p);trim(a)}return a}
  function res(a,b,p){let z=1;a=trim(a.slice());b=trim(b.slice());while(b.length>1){let m=a.length-1,n=b.length-1,r=rem(a,b,p);if(!r.length)return 0;z=mod(z*((m*n)%2?-1:1)*pow(b.at(-1),m-r.length+1,p),p);a=b;b=r}return b.length?z*pow(b[0],a.length-1,p)%p:0}
  for(const p of [5,7,11,13,17,19,23,29,31])for(const e of [1,2]){
    const q=p**e;
    for(let n=2*q+(1-2*q%4+4)%4;n<3*q;n+=4){
      if(p===n||n%p===0||n>2500)continue;
      const a=Array(n).fill(1),b=Array(2*q+1).fill(0);b[q]=1;b[2*q]=pow(2,p-2,p);
      const rhs=mod(pow(2,n,p)+1,p)*pow(3*pow(2,n-1,p)%p,p-2,p)%p;
      assert(res(a,b,p)===rhs,"full band-2 resultant");
      resultants++;
    }
  }
  assert(cases===20&&moments===300&&resultants>0,"coverage");
  return {primeCases:cases,cosetMoments:moments,signChecks,pushChecks,fullResultants:resultants};
}
console.log(JSON.stringify(replay()));
