'use strict';
// Exact finite-field checks; all modular products are checked below 2^53.
function main(){
  const assert=(b,msg)=>{if(!b)throw Error(msg)};
  function prime(n){if(n<2)return false;if(n%2===0)return n===2;for(let d=3;d*d<=n;d+=2)if(n%d===0)return false;return true}
  function power(a,b,p){let r=1;while(b){if(b%2)r=r*a%p;a=a*a%p;b=Math.floor(b/2)}return r}
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  function order(p){let r=2,d=1;while(r!==1){r=r*2%p;d++}return d}
  function find(l,q0){for(let q=q0;;q++){if(!prime(q)||q===l)continue;let p=2*l*q+1;if(prime(p)&&power(2,2*q,p)!==1&&power(2,2*l,p)!==1)return [p,l,q]}}
  const cases=[[11,101],[31,1009],[101,10007],[101,100003]].map(([l,q])=>find(l,q));
  const stats=[];
  for(const [p,l,q] of cases){
    assert(p*p<Number.MAX_SAFE_INTEGER,"exact modular product");
    const g=power(2,2*q,p),h=power(2,2*l,p);assert(g!==1&&h!==1&&power(g,l,p)===1&&power(h,q,p)===1,"orders");
    let table=new Uint8Array(p);for(let a=1;a<=(p-1)/2;a++)table[a*a%p]=1;
    const chi=x=>x===0?0:table[x]?1:-1, c3=chi(3);
    let weights=new Uint8Array(l);for(let t=0;t<l;t++)weights[t*t%l]++;
    let gpow=[];for(let v=0,a=1;v<l;v++,a=a*g%p)if(weights[v])gpow.push([a,weights[v]]);
    let qw=new Uint8Array(q);for(let t=0;t<q;t++)qw[t*t%q]++;
    const R=Math.ceil(Math.sqrt(p)), B=2*R+1;
    for(let u of [1,2,3,p-1]){
      let moment=0, pulledMoment=0, failures=0, zeros=0;
      for(let j=0,c=u;j<q;j++,c=c*h%p){
        let S=0,F=0,Z=0;
        for(const [a,w] of gpow){
          const x=c3*chi((1+c*a%p)%p);S+=w*x;if(x>=0)F+=w;if(x===0)Z+=w;
        }
        moment+=S*S;pulledMoment+=qw[j]*S*S;failures+=qw[j]*F;zeros+=qw[j]*Z;
      }
      const diag=2*l-1;
      assert(moment<=q*diag+B*(l*l-diag),"second moment");
      assert(pulledMoment<=2*moment,"fiber bound");
      assert(zeros<=2*l,"zero contribution");
      const d=BigInt(2*failures-l*q-2*l);
      assert(d<=0n||d*d<=4n*BigInt(l)*BigInt(q)**2n+BigInt(4*R+2)*BigInt(l)**2n*BigInt(q),"failure bound");
      stats.push({p,l,q,u,points:q,failures,fraction:failures/(l*q),upper:0.5+Math.sqrt(1/l+(R+0.5)/q)+1/q});
    }
  }
  const p1=67,p2=71,d1=order(p1),d2=order(p2);
  const m1=d1%2===0?d1:2*d1,m2=d2%2===0?d2:2*d2;
  assert(gcd(m1,m2)===2,"private CRT");
  const bad=(s,p)=>{const x=3*(power(2,s*s%(p-1),p)+1)%p;return x===0||power(x,(p-1)/2,p)===1};
  let b1=0,b2=0,both=0;
  for(let s=1;s<m1;s+=2)b1+=Number(bad(s,p1));
  for(let s=1;s<m2;s+=2)b2+=Number(bad(s,p2));
  for(let s=1;s<m1*m2/2;s+=2)both+=Number(bad(s,p1)&&bad(s,p2));
  assert(both===b1*b2,"CRT product");
  return {cases,cosets:stats.length,totalPoints:stats.reduce((s,x)=>s+x.points,0),nonvacuous:stats.filter(x=>x.upper<1).length,stats,crt:{m1,m2,b1,b2,both}};
}
console.log(JSON.stringify(main(),null,2));
