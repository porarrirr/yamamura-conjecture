// Exact BigInt finite-field controls; run: node Yamamura/Research/check_quantitative_local_square_obstruction.js
function replay(){
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const primes=B=>Array.from({length:B-1},(_,i)=>i+2).filter(p=>{for(let k=2;k*k<=p;k++)if(p%k===0)return false;return true});
  const sqrt=x=>{if(x<2n)return x;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){const b=(a+x/a)/2n;if(b>=a)return a;a=b}};
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  function remG(n,p,m){
    const d=m-1, mod=x=>((x%p)+p)%p;
    const inv=x=>{for(let j=1;j<p;j++)if(x*j%p===1)return j;throw Error("inverse")};
    const h=Array.from({length:d},(_,i)=>mod(m*inv(i+1)));
    const one=Array(d).fill(0);one[0]=1;
    const zero=Array(d).fill(0);
    const add=(a,b)=>a.map((x,i)=>mod(x+b[i]));
    const mul=(a,b)=>{let c=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);for(let k=2*d-2;k>=d;k--)for(let i=0;i<d;i++)c[k-d+i]=mod(c[k-d+i]-c[k]*h[i]);return c.slice(0,d)};
    const x=zero.slice();if(d===1)x[0]=mod(-h[0]);else x[1]=1;
    let r=one,g=zero;
    for(const bit of n.toString(2)){g=add(g,mul(r,g));r=mul(r,r);if(bit==="1"){g=add(g,r);r=mul(r,x)}}
    return g.every((v,i)=>v===one[i]);
  }
  let count=0, rows=[];
  for(const [H,B,M] of [[3,27,2],[5,125,2],[7,343,2],[5,31,4],[7,43,5]]){
    let L=1n;for(let j=2;j<=B;j++)L=lcm(L,BigInt(j));
    const ps=primes(B).filter(p=>p>2);
    for(const p of ps){const d=p<=H?p-2:Math.min(p-2,M-1);for(let j=1;j<=d;j++)L=lcm(L,BigInt(p)**BigInt(j)-1n)}
    const t=L.toString(2).length+4, base=1n<<BigInt(2*t);
    let low=sqrt(3n*base/2n);if(low*low<3n*base/2n)low++;
    const s=1n+L*((low-1n+L-1n)/L), n=s*s;
    check(s%2n===1n&&s>6001n&&n*2n>=3n*base&&n*4n<7n*base,"hard quarter");
    if(M===2&&B===H**3)check(n.toString(2).length*Math.LN2<8*B,"height bound");
    let actual=0;
    for(const p of ps){let P=BigInt(p),q=1n;while(q*P<=n)q*=P;let m=Number(n/q);
      check(n%P===1n,"unramified");
      check(n%BigInt(p-1)===1n,"band two seed");
      const max=p<=H?p-1:Math.min(p-1,M);
      for(let j=2;j<=max;j++){check(remG(n,p,j),"geometric remainder "+p+" "+j);count++}
      if(m<=max){actual++;if(m>1)check(remG(n,p,m),"actual band");}
    }
    rows.push({H,B,M,modulus_bits:L.toString(2).length,degree_bits:n.toString(2).length,actual_covered_primes:actual});
  }
  return {rows,remainder_checks:count};
}
console.log(JSON.stringify(replay(),null,2));
