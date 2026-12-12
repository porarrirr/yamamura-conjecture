'use strict';
function check() {
  const assert = (b,m) => {if(!b) throw Error(m)};
  const mod = (a,p) => ((a%p)+p)%p;
  function pow(a,b,p){let z=1; a=mod(a,p); b=BigInt(b);while(b){if(b&1n)z=z*a%p;a=a*a%p;b>>=1n}return z}
  const inv=(a,p)=>{assert(a%p!==0,"inverse zero");return pow(a,p-2,p)};
  const bit=(a,p)=>{const x=pow(a,(p-1)/2,p);assert(x===1||x===p-1,"zero character");return +(x===p-1)};
  function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
  function factors(n){let a=[];for(let q=2;q*q<=n;q++)if(n%q===0){let b=0;while(n%q===0){n/=q;b++}a.push([q,b])}if(n>1)a.push([n,1]);return a}
  function divs(n){let a=[1];for(const [q,b] of factors(n)){const old=a.slice();for(let k=1;k<=b;k++)a.push(...old.map(x=>x*q**k))}return a.sort((x,y)=>x-y)}
  function seed(d,p){let x=1;let fs=factors(d);for(let m=0;m<2**fs.length;m++){let u=d,k=0;for(let i=0;i<fs.length;i++)if(m>>i&1){u/=fs[i][0];k++}let z=mod(pow(-2,u,p)-1,p);x=x*(k%2?inv(z,p):z)%p}return x}
  function checkGroup(r,p,g,L){
    assert(prime(r)&&prime(p)&&p%8===3&&pow(-2,r,p)===1&&pow(-2,1,p)!==1,"prime order");
    let M=L/2; assert(pow(g,M,r)===r-1&&pow(g,L,r)===1,"generator");
    let f=Array.from({length:L},(_,j)=>bit(mod(pow(-2,pow(g,j,r),p)-1,p)*inv(mod(-3,p),p)%p,p));
    for(let j=0;j<L;j++) assert((f[j]^f[(j+M)%L])===1,"antiperiod");
    let count=0;
    for(let d=3;d<=20000;d+=2){
      let fs=factors(d); if(d%r===0)continue;
      let ks=fs.map(([q])=>Array.from({length:L},(_,k)=>k).find(k=>pow(g,k,r)===q%r));
      if(ks.some(k=>k===undefined))continue;
      let J=fs.reduce((a,[q,b],i)=>a+b*ks[i],0);
      let c=0;for(let mask=0;mask<2**fs.length;mask++){let k=J;for(let i=0;i<ks.length;i++)if(mask>>i&1)k-=ks[i];c^=f[mod(k,L)]}
      assert(c===bit(seed(d,p),p),"Möbius difference");
      if(ks.includes(0))assert(c===0,"neutral");
      else {let W=ks.reduce((a,k)=>a+(k&-k),0);if(W===M)assert(c===1,"boundary");if(W>M)assert(c===0,"vanishing")}
      count++;
    }
    return count
  }
  function trim(a){while(a.length&&a[a.length-1]===0)a.pop();return a}
  function divrem(a,b,p){a=a.slice();let q=Array(Math.max(0,a.length-b.length+1)).fill(0),u=inv(b[b.length-1],p);while(a.length>=b.length){let k=a.length-b.length,t=a[a.length-1]*u%p;q[k]=t;for(let j=0;j<b.length;j++)a[k+j]=mod(a[k+j]-t*b[j],p);trim(a)}return [trim(q),a]}
  function resultant(a,b,p){let z=1;a=trim(a.slice());b=trim(b.slice());while(b.length>1){let m=a.length-1,n=b.length-1;if(m<0)return 0;let r=divrem(a,b,p)[1];if(!r.length)return 0;let k=r.length-1;z=z*pow(b[n],m-k,p)%p;if(m*n%2)z=mod(-z,p);a=b;b=r}return b.length?z*pow(b[0],a.length-1,p)%p:0}
  function phi(d,p,cache){if(cache.has(d))return cache.get(d);let a=Array(d+1).fill(0);a[0]=p-1;a[d]=1;for(const e of divs(d))if(e<d){let [q,r]=divrem(a,phi(e,p,cache),p);assert(!r.length,"cyclotomic division");a=q}cache.set(d,a);return a}
  function actual(n,p,e,d,cache){let b=Array(n+1).fill(0);for(let j=1;j<=n;j++){let u=j,v=0;while(u%p===0){u/=p;v++}assert(v<=e,"leading exponent");if(v===e)b[j]=inv(u,p)}return resultant(phi(d,p,cache),b,p)}
  let c1=checkGroup(5,11,2,4),c2=checkGroup(17,43691,2,8);
  let controls=0;for(const [n,p,e] of [[27,11,1],[29,11,1],[289,11,2],[361,11,2],[3249,11,3]]){
    assert(2*p**e<=n&&n<3*p**e&&n%5!==0&&n%p!==0,"band");
    const cache=new Map();
    for(const d of divs(n).filter(d=>d>1&&d<=361)){
      let a=actual(n,p,e,d,cache),b=seed(d,p),ph=phi(d,p,cache).length-1;
      assert(a===b*pow(inv(2,p),ph,p)%p,"actual resultant");
      controls++;
    }
  }
  const hard=n=>{let a=1n;while(a*2n<=n)a*=2n;return 3n*a<=2n*n&&4n*n<7n*a};
  let cases=0;for(const [q,l,a,p,e,r] of [[647,1,1,11,5,5],[3,211,1,11,5,5],[3929,1,2,43691,3,17]]){
    assert(prime(q)&&(l===1||prime(l)),"prime roots");
    let n=(BigInt(q)**BigInt(a)*BigInt(l))**2n;
    assert(hard(n)&&2n*BigInt(p)**BigInt(e)<=n&&n<3n*BigInt(p)**BigInt(e),"hard band");
    assert(n%BigInt(r)===BigInt(r-1)&&n%BigInt(p)!==0n,"order");
    assert(bit(mod(pow(-2,n,p)-1,p)*inv(mod(-3,p),p)%p,p)===1,"full norm sign");
    cases++;
  }
  console.log(`PASS: ${c1+c2} conductor difference checks (${c1}, ${c2}), ${controls} independent modular actual resultants, ${cases} hard-quarter certificates`);
}
check();
