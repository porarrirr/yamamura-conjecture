// Exact finite controls, not a proof of the analytic or universal statements.
function checks(){
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const mod=(a,p)=>(a%p+p)%p;
  function pow(a,b,p){let t=1;for(;b;b=Math.floor(b/2),a=a*a%p)if(b%2)t=t*a%p;return t}
  function prime(n){if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true}
  function order(a,m){let t=1;for(let k=1;k<=m;k++){t=t*a%m;if(t===1)return k}throw Error("order")}
  function trim(a){while(a.length&&a[a.length-1]===0)a.pop();return a}
  function rem(a,b,p){a=a.slice();let ib=pow(b[b.length-1],p-2,p);for(let k=a.length-b.length;k>=0;k--){let c=a[k+b.length-1]*ib%p;if(c)for(let j=0;j<b.length;j++)a[k+j]=mod(a[k+j]-c*b[j],p)}return trim(a)}
  function gcd(a,b,p){while(b.length){let c=rem(a,b,p);a=b;b=c}return a}
  function phi(q,e){let s=q**(e-1),a=Array((q-1)*s+1).fill(0);for(let i=0;i<q;i++)a[i*s]=1;return a}
  let pairs=0, upper=0, common=0, budget=0, oddcommon=0;
  for(let q=3;q<=43;q+=2)if(prime(q)){
    let n=q*q, counts=new Map(), low=phi(q,1), high=phi(q,2);
    for(let p=3;p<=n;p+=2)if(prime(p)&&p!==q){
      let P=p;while(P*p<=n)P*=p;
      let m=Math.floor(n/P), H=Array(m+1).fill(0);for(let j=1;j<=m;j++)H[j]=pow(j,p-2,p);
      let l=gcd(low,H,p).length-1,h=gcd(high,H,p).length-1; pairs++;
      if(h){upper++;let B=order(p,q);assert(order(p,n)===B,"lifting");assert(B<=m-1,"upper degree");
        if(l){common++;assert(l+h<=m-1&&2*B<=m-1,"joint budget");if(B%2){oddcommon++;counts.set(B,(counts.get(B)||0)+1)}}
      }
    }
    for(let B=1;B<q;B+=2)if((q-1)%B===0){
      let P=Math.floor(n/(2*B+1)),res=[];
      for(let p=3;p<=P;p+=2)if(prime(p)&&p!==q&&order(p,q)===B&&pow(p,B,n)===1)res.push(p);
      let tot=res.length*(res.length+1)/2;assert(tot<=B*(1+Math.floor(P*P/n)),"pair budget");assert((counts.get(B)||0)<=res.length,"actual support subset");budget++;
    }
  }
  let residues=0;for(let a of [5,11]){let E=mod((pow(2,a,13)+1)*pow(3,11,13),13);let total=mod((pow(2,a*a,13)+1)*pow(3,11,13),13);let E2=total*pow(E,11,13)%13;assert(pow(E,6,13)===12&&pow(E2,6,13)===12&&total===1,"13 signs");residues++}
  const a=Math.log(2)/4,c=16*Math.sinh(a/2)**2/(2*a*2**.25);
  assert(c>0.29&&c<0.30,"constant");
  let examples=[];for(let q=5;q<2000;q+=2)if(prime(q)&&[5,11].includes(q%12)){let n=q*q,P=13;while(P*13<=n)P*=13;let d=2**Math.floor(Math.log2(n));if(2*P<=n&&n<3*P&&6*d<=4*n&&4*n<7*d)examples.push(q)}
  return {pairs,upper,common,oddcommon,budget,residues,c,examples:examples.slice(0,10)};
}
console.log(JSON.stringify(checks()));
