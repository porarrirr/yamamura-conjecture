// Exact modular checks; no full integer resultant or universal coverage claim.
function check(){
  const assert=(x,msg)=>{if(!x)throw Error(msg)};
  const mod=(a,m)=>((a%m)+m)%m;
  const pow=(a,b,m)=>{let y=1;a=mod(a,m);while(b){if(b%2)y=y*a%m;a=a*a%m;b=Math.floor(b/2)}return y};
  const prime=x=>x>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(x))-1)},(_,i)=>i+2).every(k=>x%k!==0);
  const order=(a,r)=>{let x=1;for(let i=1;i<=r-1;i++){x=x*a%r;if(x===1)return i}throw Error("order")};
  const bit=(x,p)=>{let y=pow(x,(p-1)/2,p);assert(y===1||y===p-1,"unit");return y===1?0:1};
  const f=(x,p)=>bit((pow(-2,x,p)-1)*pow(-3,p-2,p),p);
  const shiftDiff=(steps,r,p)=>{let result=0;for(let mask=0;mask<2**steps.length;mask++){let t=1;for(let i=0;i<steps.length;i++)if(mask>>i&1)t=t*steps[i]%r;result^=f(t,p)}return result};
  const direct=(qs,bs,r,p)=>{let c=0;for(let mask=0;mask<2**qs.length;mask++){let t=1;for(let i=0;i<qs.length;i++)t=t*pow(qs[i],bs[i]-(mask>>i&1),r)%r;c^=f(t,p)}return c};
  let blocks=0,neutral=0,boundary=0,above=0,mixedBoundary=0,resultants=0;
  const ps=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71];
  for(const [r,p] of [[5,11],[7,43],[13,2731],[17,43691],[41,83]]){
    assert(prime(r)&&prime(p)&&p%4===3&&pow(-2,r,p)===1,"detector");
    let B=1;while((r-1)%(2*B)===0)B*=2;
    let M=B/2;
    let pool=ps.filter(q=>q!==r&&q!==p);
    for(let i=0;i<pool.length;i++)for(let j=i;j<pool.length;j++)for(let k=j;k<pool.length;k++){
      const qs=[pool[i],...(j>i?[pool[j]]:[]),...(k>j?[pool[k]]:[])];
      for(let a=1;a<=3;a++){
        const E=qs.map((_,l)=>2*(1+(a+l-1)%3));
        let c=0;const visit=(bs)=>{if(bs.length===qs.length){c^=direct(qs,bs,r,p);return}for(let b=1;b<=E[bs.length];b++)visit([...bs,b])};visit([]);
        const steps=qs.map((q,l)=>pow(q,E[l],r));
        assert(c===shiftDiff(steps,r,p),"telescoping");
        blocks++;
        if(steps.includes(1)){assert(c===0,"neutral");neutral++;continue}
        const ords=steps.map(x=>order(x,r));
        const weights=ords.filter(o=>B%o===0).map(o=>B/o);
        const W=weights.reduce((a,b)=>a+b,0);
        if(W>M){assert(c===0,"above");above++}
        if(W===M){assert(c===(weights.length===steps.length?1:0),"boundary");if(weights.length===steps.length)boundary++;else mixedBoundary++}
      }
    }
  }
  const trim=a=>{while(a.length&&a[a.length-1]===0)a.pop();return a};
  const div=(f,g,p)=>{let a=f.slice(),q=Array(Math.max(0,a.length-g.length+1)).fill(0);while(a.length>=g.length){let k=a.length-g.length,c=a[a.length-1]*pow(g[g.length-1],p-2,p)%p;q[k]=c;for(let i=0;i<g.length;i++)a[i+k]=mod(a[i+k]-c*g[i],p);trim(a)}return [trim(q),a]};
  const res=(f,g,p)=>{let v=1;while(true){if(!g.length)return 0;let m=f.length-1,n=g.length-1;if(n===0)return v*pow(g[0],m,p)%p;let rr=div(f,g,p)[1];if(!rr.length)return 0;let k=rr.length-1;v=mod(v*(m*n%2?-1:1)*pow(g[n],m-k,p),p);f=g;g=rr}};
  for(const [n,p,r] of [[25,11,5],[121,43,7],[225,83,41],[3025,11,5],[3249,11,5]]){
    // Skip singular auxiliary order r | n, which is outside the theorem.
    if(n%r===0)continue;
    let pe=p;while(pe*p<=n)pe*=p;assert(2*pe<=n&&n<3*pe,"band");
    const A=Array(n+1).fill(0);for(let k=1;k<=n;k++)if(k%pe===0)A[k]=pow(k/pe,p-2,p);trim(A);
    const phis=new Map();
    const ds=Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);
    let total=0;
    for(const d of ds){let g=Array(d+1).fill(0);g[0]=p-1;g[d]=1;for(const t of ds)if(t<d&&d%t===0){let [q,rr]=div(g,phis.get(t),p);assert(!rr.length,"cyclotomic");g=q}phis.set(d,g);if(d===1)continue;const v=res(g,A,p);assert(v!==0,"actual unit");let c=bit(v,p);if(d%p===0)assert(c===0,"ramified");
      else{let qs=[],bs=[],m=d;for(let q=2;q<=m;q++)if(m%q===0){let b=0;while(m%q===0){m/=q;b++}qs.push(q);bs.push(b)}assert(c===direct(qs,bs,r,p),"actual resultant");}total^=c;resultants++;
    }
    assert(total===f(n%r,p),"full actual row");
  }
  assert(boundary>0&&above>0&&mixedBoundary>0&&resultants>0,"coverage");
  return {blocks,neutral,boundary,above,mixedBoundary,resultants};
}
console.log(JSON.stringify(check()));
