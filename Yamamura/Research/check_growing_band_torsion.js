// Exact finite controls for growing-band torsion bounds. Node.js, no dependencies.
function main() {
  const assert = (x,msg) => { if(!x) throw Error(msg); };
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const factor=n=>{const a=[];for(let q=2;q*q<=n;q++){if(n%q)continue;let k=0;while(n%q===0){n/=q;k++}a.push([q,k])}if(n>1)a.push([n,1]);return a};
  const tau=n=>factor(n).reduce((a,[q,k])=>a*(k+1),1);
  const phi=n=>factor(n).reduce((a,[q,k])=>a/q*(q-1),n);
  const divs=n=>{let a=[1];for(const [q,k] of factor(n)){let b=[];for(let i=0;i<=k;i++)for(const d of a)b.push(d*q**i);a=b}return a.sort((x,y)=>x-y)};
  const fact=n=>{let x=1n;for(let i=2;i<=n;i++)x*=BigInt(i);return x};
  const mod=(x,p)=>((x%p)+p)%p;
  function pow(a,n,p){let v=1;while(n){if(n%2)v=v*a%p;a=a*a%p;n=Math.floor(n/2)}return v}
  const order=(p,d)=>{let f=phi(d);for(const [q] of factor(f))while(f%q===0&&pow(p,f/q,d)===1)f/=q;return f};
  const torsion=(d,f)=>factor(d).reduce((a,[q,k])=>a*gcd(f,(q-1)*q**(k-1)),1);
  let packing=0,brute=0,extraction=0,primeCases=0,normChecks=0,weighted=0,controls=0,singular=0,rootOrders=0,blocks=0;
  for(let d=3;d<=3001;d+=2){
    const fac=factor(d),k=fac.length;
    for(let f=1;f<=80;f++){
      const gs=fac.map(([q])=>gcd(f,q-1));
      const ts=fac.map(([q],i)=>(q-1)/gs[i]).sort((a,b)=>a-b);
      const t=tau(f),T=BigInt(torsion(d,f)),F=BigInt(f);
      let wild=1n;for(const [q,a] of fac)wild*=BigInt(gcd(f,q**(a-1)));
      assert(F%wild===0n,"wild factor");
      for(let i=0;i<k;i++)assert(ts[i]*t>=i+1,"packing");
      assert(T<=F**BigInt(k+1),"trivial upper bound");
      assert(T*fact(k)<=F*BigInt(d)*BigInt(t)**BigInt(k),"packed upper bound");
      packing++;
      if(d<=151&&f<=24){
        let z=0;for(let x=1;x<d;x++)if(pow(x,f,d)===1)z++;
        assert(z===Number(T),"CRT brute");brute++;
      }
    }
    for(const X of [10,25,60,150,400,1000])for(const D of [2,3,5,10,20,50,100,200]){
      if(D>=X||d<=D)continue;
      if(fac.some(([q])=>q*D>X)){primeCases++;continue}
      let a=1;
      outer: for(const [q,k] of fac)for(let j=0;j<k;j++){a*=q;if(a>D)break outer}
      assert(d%a===0&&D<a&&a<=X,"extracted divisor");extraction++;
    }
  }
  const trim=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a};
  function rem(a,b,p){a=trim(a.slice());const inv=pow(b[b.length-1],p-2,p);while(a.length>=b.length&&a.length){const i=a.length-b.length,c=a[a.length-1]*inv%p;for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-c*b[j],p);trim(a)}return a}
  function pgcd(a,b,p){while(b.length){[a,b]=[b,rem(a,b,p)]}if(a.length){const inv=pow(a[a.length-1],p-2,p);a=a.map(x=>x*inv%p)}return a}
  function pmul(a,b,h,p){const v=Array(a.length+b.length-1).fill(0);if(!a.length||!b.length)return [];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]=(v[i+j]+a[i]*b[j])%p;return rem(v,h,p)}
  function xpMinusOne(n,h,p){let a=rem([0,1],h,p),v=[1];while(n){if(n%2)v=pmul(v,a,h,p);n=Math.floor(n/2);if(n)a=pmul(a,a,h,p)}if(!v.length)v=[0];v[0]=mod(v[0]-1,p);return trim(v)}
  const hmod=(m,p)=>Array.from({length:m},(_,i)=>pow(i+1,p-2,p));
  const primes=[];for(let p=3;p<=1200;p+=2)if(factor(p).length===1&&factor(p)[0][1]===1)primes.push(p);
  const btrim=a=>{while(a.length&&a[a.length-1]===0n)a.pop();return a};
  function divmon(a,b){a=a.slice();const c=Array(a.length-b.length+1).fill(0n);while(a.length>=b.length){const i=a.length-b.length,t=a[a.length-1];c[i]=t;for(let j=0;j<b.length;j++)a[i+j]-=t*b[j];btrim(a)}assert(!a.length,"exact cyclotomic division");return c}
  const cyclo=new Map();
  function cp(d){if(cyclo.has(d))return cyclo.get(d);let a=Array(d+1).fill(0n);a[0]=-1n;a[d]=1n;for(const v of divs(d))if(v<d)a=divmon(a,cp(v));cyclo.set(d,a);return a}
  function brem(a,b){a=a.slice();while(a.length>=b.length){const i=a.length-b.length,c=a[a.length-1];for(let j=0;j<b.length;j++)a[i+j]-=c*b[j];btrim(a)}return a}
  function det(A){A=A.map(r=>r.slice());let prev=1n,sign=1n;const n=A.length;for(let k=0;k<n-1;k++){if(!A[k][k]){let r=k+1;while(r<n&&!A[r][k])r++;if(r===n)return 0n;[A[r],A[k]]=[A[k],A[r]];sign=-sign}const pivot=A[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){const z=A[i][j]*pivot-A[i][k]*A[k][j];assert(z%prev===0n,"Bareiss division");A[i][j]=z/prev}A[i][k]=0n}prev=pivot}return sign*A[n-1][n-1]}
  for(let d=3;d<=31;d+=2)for(let m=2;m<=9;m++){
    const C=Array.from({length:m},(_,i)=>i+1).reduce((a,b)=>a/gcd(a,b)*b,1);
    const h=Array.from({length:m},(_,i)=>BigInt(C/(i+1)));
    const c=cp(d),s=c.length-1;
    const cols=Array.from({length:s},(_,i)=>brem(Array(i).fill(0n).concat(h),c));
    const R=det(Array.from({length:s},(_,i)=>cols.map(a=>a[i]??0n)));
    assert(R!==0n,"nonzero norm");
    for(const p of primes){if(p>101)break;if(p<=m||d%p===0)continue;
      const cv=c.map(a=>Number((a%BigInt(p)+BigInt(p))%BigInt(p)));
      const f=pgcd(cv,hmod(m,p),p).length-1;
      let v=0,z=R;while(z%BigInt(p)===0n){v++;z/=BigInt(p)}
      assert(v>=f&&(v>0)===(f>0),"valuation >= gcd degree");
      if(f){assert(f%order(p,d)===0,"orbit degree");weighted++}normChecks++;
    }
  }
  const squareBlocks=new Map();
  const ns=new Set();for(let n=9;n<=901;n+=2)ns.add(n);for(const q of primes)if(q<=43)ns.add(q*q);
  for(const n of ns){
    for(const p of primes){if(p>n/2)break;if(n%p===0)continue;let Q=p,e=1;while(Q*p<=n){Q*=p;e++}const m=Math.floor(n/Q);if(m<2||m>32)continue;
      const h=hmod(m,p),g=pgcd(h,xpMinusOne(n,h,p),p).length-1;
      const at1=h.reduce((a,b)=>(a+b)%p,0)===0?1:0;
      const isSingular=g>at1;controls++;if(isSingular){
        singular++;const D=divs(n),counts=new Map();
        for(const d of D){let k=pgcd(h,xpMinusOne(d,h,p),p).length-1;for(const b of D)if(b<d&&d%b===0)k-=counts.get(b);assert(k>=0,"exact-order degree");counts.set(d,k);
          if(k&&d>1){const f=order(p,d);assert(f<=m-1&&k%f===0,"exact-order constraint");rootOrders++}
        }
      }
      const fac=factor(n);if(fac.length===1&&fac[0][1]===2){const q=fac[0][0];for(const M of [2,4,8,16])if(M<=m&&m<=2*M){const key=[n,e,M].join(",");const t=squareBlocks.get(key)??[q,e,M,0,0];t[3]++;if(isSingular)t[4]++;squareBlocks.set(key,t)}}
    }
  }
  for(const [q,e,M,total,s] of squareBlocks.values()){
    const X=Math.floor((q*q/M)**(1/e)+1e-9)+1;
    const R=divs(q-1).filter(f=>f<=2*M).reduce((a,f)=>a+phi(f),0);
    assert(s<=R*(1+Math.floor(X/q)),"rough block bound");assert(s<=total,"block count");blocks++;
  }
  return {packing,brute,extraction,primeCases,normChecks,weighted,controls,singular,rootOrders,blocks};
}
console.log(JSON.stringify(main()));
