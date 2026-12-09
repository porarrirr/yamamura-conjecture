// Exact BigInt replay of precision descent and orbit strata; no external dependencies.
function replay() {
  const mod=(x,m)=>(x%m+m)%m;
  const inv=(a,m)=>{let [r,s,u,v]=[m,mod(a,m),0n,1n];while(s){let q=r/s;[r,s]=[s,r-q*s];[u,v]=[v,u-q*v]}if(r!==1n)throw Error("inverse");return mod(u,m)};
  const trim=a=>{a=a.slice();while(a.length&&a.at(-1)===0n)a.pop();return a};
  const div=(a,b,M)=>{a=trim(a.map(x=>mod(x,M)));const q=Array(Math.max(0,a.length-b.length+1)).fill(0n);const u=inv(b.at(-1),M);while(a.length>=b.length){let i=a.length-b.length,c=mod(a.at(-1)*u,M);q[i]=c;for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-c*b[j],M);a=trim(a)}return [trim(q),a]};
  const gcd=(a,b,p)=>{while(b.length){[a,b]=[b,div(a,b,p)[1]]}const u=inv(a.at(-1),p);return a.map(x=>mod(x*u,p))};
  const mul=(a,b,M,Q)=>{let c=Array(Math.max(0,a.length+b.length-1)).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],M);return div(c,Q,M)[1]};
  const pow=(a,k,M,Q)=>{let b=[1n];a=div(a,Q,M)[1];while(k){if(k&1n)b=mul(a,b,M,Q);a=mul(a,a,M,Q);k>>=1n}return b};
  const scalarpow=(a,k,M)=>{let b=1n;while(k){if(k&1n)b=mod(b*a,M);a=mod(a*a,M);k>>=1n}return b};
  const val=(x,p)=>{if(!x)throw Error("zero valuation");let a=0;while(x%p===0n){a++;x/=p}return a};
  const coeff=(j,p,e,M)=>{let a=0;while(j%p===0n){j/=p;a++}return mod(p**BigInt(e-a)*inv(j,M),M)};
  const geom=n=>Array(n).fill(1n);
  const band=(n,p)=>{let q=1,e=0;while(q*p<=n){q*=p;e++}return [q,e,Math.floor(n/q)]};
  const poly=(n,p,e,h,k)=>{const M=p**BigInt(k);let B=[mod(p**BigInt(e),M)];for(let j=1;j<=Math.floor(n/Number(p**BigInt(h)));j++)B.push(coeff(BigInt(j),p,e-h,M));return trim(B)};
  const det=A=>{A=A.map(r=>r.slice());let d=1n,s=1n;for(let k=0;k<A.length-1;k++){let i=k;while(i<A.length&&!A[i][k])i++;if(i===A.length)return 0n;if(i!==k){[A[i],A[k]]=[A[k],A[i]];s=-s}let t=A[k][k];for(let i=k+1;i<A.length;i++)for(let j=k+1;j<A.length;j++){const a=A[i][j]*t-A[i][k]*A[k][j];if(a%d)throw Error("Bareiss exact division");A[i][j]=a/d}for(let i=k+1;i<A.length;i++)A[i][k]=0n;d=t}return A.length?s*A.at(-1).at(-1):1n};
  const norm=(B,Q,M)=>{let d=Q.length-1;if(!d)return 1n;let a=div(B,Q,M)[1],A=Array.from({length:d},()=>Array(d).fill(0n));for(let j=0;j<d;j++){for(let i=0;i<d;i++)A[i][j]=a[i]??0n;a=div([0n,...a],Q,M)[1]}return mod(det(A),M)};
  const evalpoly=(B,t,M,Q)=>{let y=[];for(let i=B.length-1;i>=0;i--){y=mul(y,t,M,Q);if(!y.length)y=[0n];y[0]=mod(y[0]+B[i],M);y=trim(y)}return y};
  const check=(x,msg)=>{if(!x)throw Error(msg)};
  const sign=(x,p)=>Number(scalarpow(mod(x,p),(p-1n)/2n,p)===1n?1:-1);
  const strata=(n,p,e,m,k,a,h,B)=>{const M=p**BigInt(k),d=Number(p**BigInt(a)),r=n/d,G=geom(r);
    const H=[0n,...Array.from({length:m},(_,i)=>inv(BigInt(i+1),p))];
    let S=gcd(G,trim(H),p), C=div(G,S,p)[0], v=0,unit=norm(H,C,p), depth=0;
    check(unit!==0n,"complement zero");
    let identity=0;
    if(d>1){let z=mod(B.reduce((x,y)=>x+y,0n),M);if(!z)return null;identity=val(z,p)}
    for(let j=1;S.length>1&&j<k;j++){
      const E=p**BigInt(k-1)*inv(p**BigInt(k-1),BigInt(r));
      const t=pow([0n,1n],E,M,S);
      check(JSON.stringify(pow(t,BigInt(r),M,S).map(String))==='["1"]',"torsion lift");
      const y=evalpoly(B,t,M,S),pj=p**BigInt(j);
      check(y.every(x=>x%pj===0n),"stratum divisibility");
      const L=trim(y.map(x=>mod(x/pj,p))),next=gcd(S,L,p),D=div(S,next,p)[0];
      v+=j*(D.length-1); if(D.length>1){depth=Math.max(depth,j);unit=mod(unit*norm(L,D,p),p)} S=next;
    }
    if(S.length>1)return null;
    return {v:d*v+(d-1)*identity,sign:sign(unit,p),depth};
  };
  let congr=0,completed=0,ramified=0,singular=0,deep=0,negative=0,odd=0;const examples=[];
  for(const n of [3,5,7,9,11,15,17,21,25,27,31,35,49,81])for(const P of [3,5,7,11,13,17,19,23])if(P<=n){
    const p=BigInt(P),[q,e,m]=band(n,P),a=val(BigInt(n),p);
    for(let k=1;k<=3;k++){const M=p**BigInt(k),h=Math.max(e-k+1,0),d=Number(p**BigInt(Math.min(a,h))),N=n/d,B=poly(n,p,e,h,k),A=poly(n,p,e,0,k);
      const actual=norm(A,geom(n),M),rhs=mod(scalarpow(B.reduce((x,y)=>x+y,0n),BigInt(d-1),M)*scalarpow(norm(B,geom(N),M),BigInt(d),M),M);
      check(actual===rhs,`compression ${n},${P},${k}`);congr++;
      if(h<a)continue;
      const z=strata(n,p,e,m,k,a,h,B);if(!z)continue;
      const K=z.v+1, MM=p**BigInt(K),full=norm(poly(n,p,e,0,K),geom(n),MM);
      check(full!==0n&&val(full,p)===z.v&&sign(full/p**BigInt(z.v),p)===z.sign,`stratum ${n},${P},${k}`);
      completed++;if(a)ramified++;if(z.depth)singular++;if(z.depth>=2)deep++;
      if(z.sign<0)negative++;if(z.v%2)odd++;
      if(n===49&&[19,23].includes(P)&&k===1)examples.push([n,P,z.v,z.sign]);
    }
  }
  return {congruences:congr,completed,ramified,singular,deep,negative,odd,examples};
}
console.log(JSON.stringify(replay(), null, 2));
