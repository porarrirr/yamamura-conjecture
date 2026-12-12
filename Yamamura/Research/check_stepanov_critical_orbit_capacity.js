// Exact finite controls for the prose Stepanov bound; not a proof of witness existence.
console.log(JSON.stringify((function check(){
  const assert=(b,s)=>{if(!b)throw Error(s)};
  const mod=(x,p)=>((x%p)+p)%p;
  function power(a,k,p){let v=1;while(k){if(k%2)v=mod(v*a,p);a=mod(a*a,p);k=Math.floor(k/2)}return v}
  const inv=(a,p)=>power(a,p-2,p);
  function trim(a){while(a.length&&a[a.length-1]===0)a.pop();return a}
  function mul(a,b,p,cap=Infinity){let c=Array(Math.min(cap,Math.max(0,a.length+b.length-1))).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length&&i+j<c.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],p);return trim(c)}
  function rem(a,b,p){a=a.slice();const u=inv(b[b.length-1],p);while(a.length>=b.length){let j=a.length-b.length,v=mod(a[a.length-1]*u,p);for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-v*b[i],p);trim(a)}return a}
  function gcd(a,b,p){while(b.length){let c=rem(a,b,p);a=b;b=c}return a.map(x=>mod(x*inv(a[a.length-1],p),p))}
  function f(n,p){return [1,...Array.from({length:n},(_,i)=>inv(i+1,p))]}
  function reduce(M,p){M=M.map(r=>r.slice());let piv=[],r=0;for(let c=0;c<M[0].length&&r<M.length;c++){let i=r;while(i<M.length&&!M[i][c])i++;if(i===M.length)continue;[M[r],M[i]]=[M[i],M[r]];let u=inv(M[r][c],p);M[r]=M[r].map(x=>mod(x*u,p));for(let j=0;j<M.length;j++)if(j!==r&&M[j][c]){let v=M[j][c];for(let k=c;k<M[j].length;k++)M[j][k]=mod(M[j][k]-v*M[r][k],p)}piv.push(c);r++}return {M,piv}}
  let rankChecks=0,gcdChecks=0,auxChecks=0;
  for(const [n,p] of [[9,11],[15,17],[25,31],[27,29],[49,53],[63,67],[81,83],[121,127]]){
    const F=f(n,p), q=Array(n+1).fill(0);q[0]=p-1;q[n]=1;
    const g=gcd(F,q,p);const t=Math.floor(Math.cbrt(n)+1e-9),A=t*t,B=t,C=2*t,D=A;
    const K=Math.floor((A-1+n*(B+C-2))/D);
    assert(g.length-1<=K+1,"gcd bound including possible root 1");gcdChecks++;
    for(let b=1;b<=Math.min(n,6);b++){
      const a=Math.floor(n/b),cols=[];let u=[1];
      for(let j=0;j<b;j++){for(let i=0;i<a;i++)cols.push([...Array(i).fill(0),...u].slice(0,n));u=mul(u,F,p,n)}
      const M=Array.from({length:n},(_,i)=>cols.map(c=>c[i]||0));
      assert(reduce(M,p).piv.length===a*b,"jet rank");rankChecks++;
    }
    if(n!==25&&n!==27&&n!==49)continue;
    const vars=[];for(let c=0;c<C;c++)for(let b=0;b<B;b++)for(let a=0;a<A;a++)vars.push([a,b,c]);
    const offsets=[];let rows=0;for(let j=0;j<D;j++){offsets.push(rows);rows+=A+j}
    const M=Array.from({length:rows},()=>Array(vars.length).fill(0));
    const key=(a,b,c)=>`${a},${b},${c}`;
    function add(map,a,b,c,v){const k=key(a,b,c);map.set(k,mod((map.get(k)||0)+v,p))}
    for(let i=0;i<vars.length;i++){
      let map=new Map([[key(...vars[i]),1]]);
      for(let j=0;j<D;j++){
        let next=new Map();
        for(const [k,v] of map){if(!v)continue;const [a,b,c]=k.split(",").map(Number);
          if(b===0)M[offsets[j]+a][i]=mod(M[offsets[j]+a][i]+v,p);
          if(a){add(next,a,b,c,v*a);add(next,a+1,b,c,-v*a)}
          if(b){add(next,a+1,b-1,c,v*b);add(next,a+1,b-1,c+1,-v*b)}
          if(c){add(next,a,b,c,v*n*c);add(next,a+1,b,c,-v*n*c)}
        }map=next;
      }
    }
    const rr=reduce(M,p), used=new Set(rr.piv),free=vars.findIndex((_,i)=>!used.has(i)),lambda=Array(vars.length).fill(0);assert(free>=0,"nullity");lambda[free]=1;
    rr.piv.forEach((c,i)=>lambda[c]=mod(-rr.M[i][free],p));
    let out=Array(A+n*(B+C-2)).fill(0);let powers=[[1]];for(let b=1;b<B;b++)powers.push(mul(powers[b-1],F,p));
    vars.forEach(([a,b,c],i)=>{for(let j=0;j<powers[b].length;j++)out[a+n*c+j]=mod(out[a+n*c+j]+lambda[i]*powers[b][j],p)});
    trim(out);assert(out.length>0,"aux nonzero");assert(out.length-1<=A-1+n*(B+C-2),"aux degree");
    const crit=gcd(F,Array(n).fill(1),p);let gd=[1];for(let j=0;j<D;j++)gd=mul(gd,crit,p);assert(rem(out,gd,p).length===0,"aux multiplicity");auxChecks++;
  }
  const a=10331n,b=11279n,n=(a*b)**2n,p=65355846144702199n;
  function bp(x,e,m){let z=1n;while(e){if(e&1n)z=z*x%m;x=x*x%m;e>>=1n}return z}
  function bg(x,y){while(y){[x,y]=[y,x%y]}return x<0n?-x:x}
  function smallPrime(x){if(x<2n)return false;for(let i=2n;i*i<=x;i++)if(x%i===0n)return false;return true}
  const fs=[2n,3n,1091n,4049n,7433n,331739n];assert(fs.every(smallPrime)&&smallPrime(a)&&smallPrime(b),"small primality");assert(fs.reduce((x,y)=>x*y,1n)===p-1n,"factorization");
  assert(bp(3n,p-1n,p)===1n&&fs.every(q=>bg(bp(3n,(p-1n)/q,p)-1n,p)===1n),"Lucas certificate");
  function factors(x){let l=[];for(let i=2n;i*i<=x;i++){if(x%i===0n){l.push(i);while(x%i===0n)x/=i}}if(x>1n)l.push(x);return l}
  function ordCheck(m,o){assert(bp(p,o,m)===1n&&factors(o).every(q=>bp(p,o/q,m)!==1n),"order exact")}
  const B=(a-1n)*(b-1n)/4n,J=a,ord=B*J;
  ordCheck(a*a,a*(a-1n)/2n);ordCheck(b*b,(b-1n)/2n);ordCheck(a*b,B);ordCheck(n,ord);
  const t=238566n;assert(t**3n<=n&&(t+1n)**3n>n,"cube root");
  const K=(t*t-1n+n*(3n*t-2n))/(t*t);
  assert(4n*n>=6n*(2n**53n)&&4n*n<7n*(2n**53n),"hard quarter");
  assert(J*(J+1n)*B<=n&&ord>K&&ord%2n===1n&&p>n,"strict comparison");
  // Check every possible relative degree L of the maximal conductor.
  const ds=[1n,a,a*a,b,a*b,a*a*b,b*b,a*b*b,n];
  const orders=new Map([[1n,1n]]);
  for(const d of ds.slice(1)){let e=ord;for(const q of factors(ord))while(e%q===0n&&bp(p,e/q,d)===1n)e/=q;orders.set(d,e)}
  let old=[];for(const L of ds){if(L<n&&ord===L*orders.get(n/L)){assert(L*(L+1n)*orders.get(n/L)<=n,"old capacity");old.push(String(L))}}
  return {rankChecks,gcdChecks,auxChecks,strict:{n:String(n),p:String(p),order:String(ord),K:String(K),oldEligibleL:old}};
})(),null,2));
