// Exact finite controls for the quantitative polynomial parameter sieve.
// No external dependencies; does not verify the analytic estimates.
function main(log){
  const assert=(c,s)=>{if(!c)throw Error(s)};
  const mod=(x,m)=>((x%m)+m)%m;
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
  function pow(a,n,p){let z=1;a=mod(a,p);while(n){if(n%2)z=z*a%p;a=a*a%p;n=Math.floor(n/2)}return z}
  function ev(f,t,m){let z=0;for(let i=f.length-1;i>=0;i--)z=mod(z*t+f[i],m);return z}
  const chi=(x,p)=>{x=mod(x,p);return x===0?0:pow(x,(p-1)/2,p)===1?1:-1};
  const p=24806759,r=31,Q=400109,o=r*Q;
  assert([p,r,Q].every(prime)&&pow(2,o,p)===1&&pow(2,r,p)!==1&&pow(2,Q,p)!==1,"order");
  assert(p*p<Number.MAX_SAFE_INTEGER,"exact products");
  const g=pow(2,Q*pow(Q,r-2,r),p),h=pow(2,r*pow(r,Q-2,Q),p);
  assert(g*h%p===2&&pow(g,r,p)===1&&pow(h,Q,p)===1,"CRT generators");
  const tab=new Int8Array(p);tab.fill(-1);tab[0]=0;
  for(let x=1;x<=(p-1)/2;x++)tab[x*x%p]=1;
  let tables=0,cosetPoints=0,good=0,fibers=0,nonvacuous=0;
  for(const f of [[0,0,1],[1,4],[1,1,0,1],[1,0,4]]){
    const d=f.length-1;
    for(const unit of [false,true]){
      const vals=new Map();
      for(let x=unit?1:0;x<r;x++){const v=ev(f,x,r);vals.set(v,(vals.get(v)||0)+1)}
      const J=vals.size,N=r-(unit?1:0);
      assert(J*d>=N,"private fiber");
      const roots=[...vals].map(([v,w])=>[pow(g,v,p),w]);
      const bads=new Uint8Array(Q);
      let bad=0,moment=0,c=1;
      for(let j=0;j<Q;j++){
        let S=0,pos=0,neg=0,zeros=0;
        for(const [z,w] of roots){
          const a=tab[3*(1+c*z%p)%p];S+=a;
          if(a>0)pos+=w;else if(a<0)neg+=w;else zeros++;
        }
        assert(zeros<=1,"distinct roots");
        moment+=S*S;
        if(2*Math.abs(S)>J){bad++;bads[j]=1}
        else if(J>=4){assert(8*d*pos>=N&&8*d*neg>=N,"two-sided pullback");good++}
        c=c*h%p;
      }
      assert(c===1,"coset cycle");
      const B=Math.ceil(Math.sqrt(p))+1;
      assert(moment<=Q*J+J*J*6*B,"second moment");
      assert(bad*J<=8*Q+24*B*J,"tail bound");
      if(8*Q+24*B*J<J*Q)nonvacuous++;
      const seen=new Uint8Array(Q);let badPreimages=0;
      for(let x=unit?1:0;x<Q;x++){const v=ev(f,x,Q);seen[v]++;assert(seen[v]<=d,"large-prime fiber");badPreimages+=bads[v];fibers++}
      assert(badPreimages<=d*bad,"bad baseline transfer");
      tables++;cosetPoints+=Q;
      log(["coset",f.join(","),unit?"units":"all","J",J,"bad",bad,"preimages",badPreimages,"bound",(8/J+24*B/Q).toFixed(6)].join(" "));
    }
  }
  function crt(b,m,v,q){return b+m*mod((v-b%q)*pow(m%q,q-2,q),q)}
  const data=[[239,7,17,119],[419,11,19,418]];
  const M0=data.reduce((a,[p,r,Q,o])=>lcm(lcm(a,p),o/r),4);
  assert(data.every(([p,r,Q,o])=>prime(p)&&prime(r)&&prime(Q)&&gcd(M0,r)===1&&pow(2,o,p)===1),"private CRT");
  let crtChecks=0,products=0,zeroCases=0;
  for(const f of [[1,0,4],[1,0,0,4],[1,4]]){
    for(let j=0;j<128;j++){
      const b=mod(131071*j+29,M0);
      const counts=[new Array(7),new Array(11)];
      for(let i=0;i<2;i++){
        const [p,r,Q,o]=data[i];
        let k=1;while(k*r%(o/r)!==1)k++;
        const g=pow(2,(o/r)*pow(o/r,r-2,r),p),h=pow(2,r*k,p);
        for(let v=0;v<r;v++){
          const n0=ev(f,b,p),z=pow(g,ev(f,v,r),p)*pow(h,ev(f,b,o/r),p)%p;
          counts[i][v]=chi(3*n0*(1+z),p);
        }
      }
      let both=0;
      for(let a=0;a<7;a++)for(let c=0;c<11;c++){
        const t=crt(crt(b,M0,a,7),M0*7,c,11);
        const signs=data.map(([p,r,Q,o])=>chi(3*ev(f,t%p,p)*(1+pow(2,ev(f,t%o,o),p)),p));
        assert(signs[0]===counts[0][a]&&signs[1]===counts[1][c],"full CRT factorization");
        if(signs[0]<0&&signs[1]<0)both++;
        if(signs.includes(0))zeroCases++;
        crtChecks++;
      }
      assert(both===counts[0].filter(x=>x<0).length*counts[1].filter(x=>x<0).length,"conditional product");products++;
    }
  }
  log({tables,cosetPoints,good,fibers,nonvacuous,crtChecks,products,zeroCases});
}
main(console.log);
