// Exact finite controls for simultaneous-power-family-sieve.md.
// No analytic or universal assertion is tested by this script.
function check() {
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const pow=(a,k,p)=>{let z=1;a%=p;while(k>0){if(k%2)z=z*a%p;k=Math.floor(k/2);a=a*a%p;}return z};
  const powBig=(a,k,p)=>{let z=1n;a%=p;while(k>0n){if(k&1n)z=z*a%p;k>>=1n;a=a*a%p;}return z};
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
  const factors=n=>{let f=[];for(let d=2;d*d<=n;d++)if(n%d===0){f.push(d);while(n%d===0)n/=d}if(n>1)f.push(n);return f};
  const ord=p=>{let o=p-1;for(let q of factors(o))while(o%q===0&&pow(2,o/q,p)===1)o/=q;return o};
  const chi=(a,p)=>{let v=pow(a%p,(p-1)/2,p);return v===p-1?-1:v};
  let cases=0,moments=0,patterns=0,crt=0,nonempty=0,rootTests=0;
  // Actual cyclic-subgroup pullbacks; finite controls, not a proof of the Weil bound.
  let selected=[];
  for(let p=1009;p<20000&&selected.length<10;p+=2)if(prime(p)){
    const o=ord(p), Q=Math.max(...factors(o));
    if(Q>p**0.55&&o%(Q*Q)!==0)selected.push([p,o,Q]);
  }
  assert(selected.length===10,"selected prime count");
  for(let [p,o,Q] of selected){
    let b=o/Q, j=0;while(j%b!==1%b || j%Q!==0)j++;
    let g=pow(2,j,p), v=pow(2,(o+1-j)%o,p);
    assert(g*v%p===2 && pow(g,b,p)===1 && pow(v,Q,p)===1 && v!==1,"CRT components");
    let powers=Array(Q);powers[0]=1;for(let x=1;x<Q;x++)powers[x]=powers[x-1]*v%p;
    for(let a of [[1,3,5],[31,33]])for(let h of [1,2,3])for(let residue of [0,1,7]){
      let k=2*h,r=a.length,S=1<<r, u=pow(g,pow(residue,k,b===1?1:b),p);
      let f=Array.from({length:S},()=>Array(Q).fill(1));
      for(let t=0;t<Q;t++){
        let w=u*powers[t]%p, vals=a.map(ai=>chi(3*(1+pow(w,ai*ai,p)),p));
        for(let mask=1;mask<S;mask++){let z=1;for(let i=0;i<r;i++)if(mask>>i&1)z*=vals[i];f[mask][t]=z;}
      }
      // R fixed, primes above S=sum of a_i^2; use exact modular powers.
      let bs=[];for(let c=a.reduce((z,ai)=>z+ai*ai,0)+1;bs.length<4;c++)if(prime(c)&&c%Q!==0)bs.push(c);
      const R=bs.length, xp=Array.from({length:Q},(_,x)=>pow(x,k,Q)), bp=bs.map(z=>pow(z,k,Q));
      let sums=Array(S).fill(0), all=0, zero=0, hist=Array(S).fill(0);
      for(let x=0;x<Q;x++){
        let t=xp[x], mask=0, good=true;
        for(let i=0;i<r;i++){let w=f[1<<i][t];if(w===0)good=false;else if(w<0)mask|=1<<i;}
        if(good){hist[mask]++;all++;}else zero++;
        for(let m=0;m<S;m++)sums[m]+=f[m][t];
      }
      assert(all+zero===Q && zero<=r*k,"zero count");
      for(let m=1;m<S;m++){
        let av=Array.from({length:Q},(_,t)=>bp.reduce((z,w)=>z+f[m][w*t%Q],0));
        assert(xp.reduce((z,t)=>z+av[t],0)===R*sums[m],"multiplier identity");
        const second=av.reduce((z,t)=>z+t*t,0);
        assert((R*sums[m])**2<=Q*k*second,"pullback Cauchy");
        moments++;
      }
      for(let e=0;e<S;e++){
        let walsh=0;for(let m=0;m<S;m++){let z=1;for(let i=0;i<r;i++)if((m>>i&1)&&(e>>i&1))z=-z;walsh+=z*sums[m];}
        let direct=0;for(let t of xp){let z=1;for(let i=0;i<r;i++)z*=1+((e>>i&1)?-1:1)*f[1<<i][t];direct+=z;}
        assert(walsh===direct && direct>=S*hist[e] && direct-S*hist[e]<=S*zero,"pattern identity");
        patterns++;if(hist[e]>0)nonempty++;
      }
      for(let x=0;x<10;x++){
        // Choose t=residue mod b and x mod Q.
        let t=residue;while(t%Q!==x)t+=b;
        for(let ai of a){
          let N=BigInt(ai)**2n*BigInt(t)**BigInt(k);
          let actual=Number(powBig(2n,N,BigInt(p)));
          let via=pow(u*powers[pow(x,k,Q)]%p,ai*ai,p);
          assert(actual===via,"exponent CRT");crt++;
        }
      }
      cases++;
    }
  }
  // Root-intersection degree identity in the proof, and strict capacity.
  for(let a of [[1,3,5],[31,33],[3,5,7]])for(let k of [2,4,6]){
    let S=a.reduce((z,x)=>z+x*x,0), bs=[];
    for(let c=S+1;bs.length<3;c++)if(prime(c))bs.push(c);
    const gcdB=(x,y)=>{while(y)[x,y]=[y,x%y];return x};
    for(let b of bs)for(let d of bs)if(b!==d){
      let max=Math.max(...a), count=0n;
      for(let c of a){
        let A=BigInt(max)**2n*BigInt(b)**BigInt(k), D=BigInt(c)**2n*BigInt(d)**BigInt(k);
        let g=gcdB(A,D);assert(g===BigInt(gcd(max*max,c*c)),"root intersection gcd");
        count+=g;
      }
      assert(BigInt(b)**BigInt(k)>count,"unique root capacity");rootTests++;
    }
  }
  // A common witness in the hard quarter, not a finite-coverage claim.
  const t=9n, p=137n, e=3n, q=p**e, ns=[31n,33n].map(a=>(a*t*t)**2n);
  assert(prime(Number(p)),"example prime");
  for(let n of ns){
    let d=1n;while(2n*d<=n)d*=2n;
    assert(3n*d<=2n*n&&4n*n<7n*d,"hard quarter");
    assert(2n*q<=n&&n<3n*q,"common band");
    let v=3n*(1n+powBig(2n,n,p))%p;
    assert(powBig(v,(p-1n)/2n,p)===p-1n,"common negative sign");
  }
  return {selected,cases,moments,patterns,nonempty,crt,rootTests,example:{t:String(t),p:String(p),e:String(e),n:ns.map(String),residues:ns.map(n=>String(3n*(1n+powBig(2n,n,p))%p))}};
}
console.log(JSON.stringify(check(),null,2));
