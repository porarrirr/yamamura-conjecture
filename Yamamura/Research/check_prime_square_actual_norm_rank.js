// Exact finite controls for prime-square actual-norm rank density.
function verifyPrimeSquareRanks() {
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const mod=(a,p)=>((a%p)+p)%p;
  function pow(a,e,p){let b=1;a=mod(a,p);while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2)}return b}
  function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true}
  function bgcd(a,b){while(b)[a,b]=[b,a%b];return a}
  const chi=(a,p)=>{let x=pow(a,(p-1)/2,p);return x===0?0:x===1?1:-1};
  function trim(a){while(a.length && a[a.length-1]===0)a.pop();return a}
  function rem(a,b,p){a=a.slice();const inv=pow(b[b.length-1],p-2,p);while(a.length>=b.length){let shift=a.length-b.length,c=a[a.length-1]*inv%p;for(let j=0;j<b.length;j++)a[j+shift]=mod(a[j+shift]-c*b[j],p);trim(a)}return a}
  function res(a,b,p){a=trim(a.slice());b=trim(b.slice());if(!a.length||!b.length)return 0;let m=a.length-1,n=b.length-1;if(n===0)return pow(b[0],m,p);if(m===0)return pow(a[0],n,p);let t=rem(a,b,p);if(!t.length)return 0;return mod((m*n%2?-1:1)*pow(b[n],m-(t.length-1),p)*res(b,t,p),p)}
  function phi(q,level){const step=level===1?1:q,a=Array((q-1)*step+1).fill(0);for(let j=0;j<q;j++)a[j*step]=1;return a}
  function intPoly(n){let L=1n;for(let i=1;i<=n;i++){let j=BigInt(i);L=L/bgcd(L,j)*j}return {L,coeff:[L,...Array.from({length:n},(_,j)=>L/BigInt(j+1))]}}
  function band(n,p){let P=1,e=0;while(P*p<=n){P*=p;e++}return [Math.floor(n/P),P,e]}
  function seed(q,p){let x=mod(pow(2,q,p)+1,p),y=mod(pow(2,q*q,p)+1,p);return [x*pow(3,p-2,p)%p,y*pow(x,p-2,p)%p]}
  let cells=0,controls=0,safe=0;
  for(const [r,p] of [[5,11],[13,2731],[17,43691],[29,59],[37,25781083],[41,83],[53,107],[89,179],[97,971]]){
    assert(prime(r)&&prime(p)&&r%4===1&&p%4===3&&pow(-2,r,p)===1&&mod(-2,p)!==1,"pool");
    const count={"1,1":0,"1,-1":0,"-1,1":0,"-1,-1":0};
    for(let t=1;t<r;t++){
      const x=mod(1-pow(-2,t,p),p),y=mod(1-pow(-2,t*t,p),p);
      const a=chi(x*pow(3,p-2,p)%p,p),b=chi(y*pow(x,p-2,p)%p,p);
      assert(a&&b,"nonzero");count[[a,b].join(",")]++;cells++;
    }
    assert(Object.values(count).every(c=>c===(r-1)/4),"balanced");
  }
  for(const q of [5,7,11,13,17,19,23,29]){
    const n=q*q,{L,coeff}=intPoly(n);
    for(let p=5;p<=Math.min(n,350);p++){
      if(!prime(p)||p===q)continue;
      const [m,P]=band(n,p);if(m!==2)continue;
      const a=coeff.map(c=>Number(c%BigInt(p))),sc=Number((L/BigInt(P))%BigInt(p));
      const b=seed(q,p);
      if((pow(2,q,p)+1)%p===0||(pow(2,n,p)+1)%p===0)continue;
      for(const j of [1,2]){
        const f=phi(q,j),deg=f.length-1,actual=res(f,a,p);
        assert(actual===pow(sc*pow(2,p-2,p)%p,deg,p)*b[j-1]%p,`actual ${q} ${p} ${j}`);
        controls++;
      }
    }
  }
  const q=7,n=49,{coeff}=intPoly(n);
  for(const [p,a,b] of [[19,1,-1],[23,-1,1]]){
    assert(chi(res(phi(q,1),coeff.map(c=>Number(c%BigInt(p))),p),p)===a,"49 lower");
    assert(chi(res(phi(q,2),coeff.map(c=>Number(c%BigInt(p))),p),p)===b,"49 upper");
  }
  for(const q of [5,7,11,23]){
    assert(prime(q)&&prime((q-1)/2),"safe q");
    const n=q*q,{coeff}=intPoly(n);
    for(let p=3;p<=n;p++){
      if(!prime(p)||p===q)continue;
      let B=1;while(pow(p,B,q)!==1)B++;
      if(B%2===0)continue;
      const a=coeff.map(c=>Number(c%BigInt(p)));
      assert(res(phi(q,1),a,p)!==0||res(phi(q,2),a,p)!==0,`small collision ${q} ${p}`);
      safe++;
    }
  }
  return {cells,controls,safe};
}
console.log('PASS', JSON.stringify(verifyPrimeSquareRanks()));
