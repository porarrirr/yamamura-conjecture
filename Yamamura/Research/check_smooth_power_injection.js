// Exact integer checks; run with Node.js. No analytic or Lean theorem is certified.
function check() {
  const assert = (b, message) => { if (!b) throw Error(message); };
  const L = 131072, composite = Array(L+1).fill(false), powers = [];
  for (let p=2;p*p<=L;p++) if (!composite[p]) {
    for(let k=p*p;k<=L;k+=p) composite[k]=true;
    for(let k=p*p;k<=L;k*=p) powers.push([k,p]);
  }
  powers.sort((a,b)=>a[0]-b[0]);
  let lo=0,hi=0,r=0,maxCard=0,checks=0;
  const active = new Map();
  for(let n=1;n<=L;n++) {
    while((r+1)*(r+1)<=n) r++;
    while(lo<hi && 2*powers[lo][0]<=n) {
      const [k,p]=powers[lo++];
      assert(active.get(p)===k,"removal"); active.delete(p);
    }
    while(hi<powers.length && powers[hi][0]<=n) {
      const [k,p]=powers[hi++];
      assert(2*k>n && !active.has(p),"base injection");
      active.set(p,k);
    }
    assert(active.size<=r,"cardinality");
    maxCard=Math.max(maxCard,active.size);
    for(const [p,k] of active) {
      assert(p*p<=n && k<=n && n<2*k && 4*n<=9*k,"term bounds");
      checks++;
    }
  }
  const p=11,d=116423,c=4,M=11n**7n;
  function mod(a,m){return ((a%m)+m)%m;}
  function inv(a,m){
    let b=m,x=1n,y=0n;
    while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}
    assert(a===1n,"inverse");return mod(x,m);
  }
  function powmod(a,e,m){let x=1n;while(e){if(e&1n)x=x*a%m;a=a*a%m;e>>=1n;}return x;}
  let H=0n;
  for(let k=1;k<=d;k++){
    let u=k,e=0;while(u%p===0){u/=p;e++;}
    H=mod(H+11n**BigInt(c-e)*inv(BigInt(u),M),M);
  }
  assert(H===5314683n && H/11n**4n===363n,"harmonic residue");
  const m=7, im=a=>Number(inv(BigInt(a),11n)), fm=a=>((a%p)+p)%p;
  const lc=im(m);
  const h=Array.from({length:m},(_,j)=>j===0?0:fm(im(j)*im(lc)));
  const timesX=a=>{let high=a[m-1],b=[0,...a.slice(0,m-1)];return b.map((v,j)=>fm(v-high*h[j]));};
  let a=Array(m).fill(0),g=Array(m).fill(0);a[0]=1;
  for(let j=0;j<d;j++){g=g.map((v,i)=>fm(v+a[i]));a=timesX(a);}
  assert(g.join(",")==="1,6,3,8,9,7,9","geometric remainder");
  const cols=[g];for(let j=1;j<m;j++)cols.push(timesX(cols[j-1]));
  const A=Array.from({length:m},(_,i)=>cols.map(col=>col[i]));
  let det=1;
  for(let i=0;i<m;i++){
    let j=i;while(j<m && A[j][i]===0)j++;
    assert(j<m,"nonzero norm");
    if(j!==i){[A[i],A[j]]=[A[j],A[i]];det=fm(-det);}
    let v=A[i][i];det=fm(det*v);
    for(let k=i+1;k<m;k++){let q=fm(A[k][i]*im(v));for(let l=i;l<m;l++)A[k][l]=fm(A[k][l]-q*A[i][l]);}
  }
  const res=fm(det*Number(powmod(BigInt(lc),BigInt(d-1),11n)));
  assert(det===6 && res===10 && fm(d*res)===1,"local unit");
  return {windows:L,powers:powers.length,maxCard,checks,harmonicScaled:String(H),remainder:g,det,res,unit:fm(d*res),degree:d*11**3};
}
console.log(JSON.stringify(check()));
