"use strict";
function run(limit=2000) {
  const primes=[]; for(let p=5;p<=limit;p+=2)if([...Array(Math.floor(Math.sqrt(p))-1)].every((_,i)=>p%(i+2)))primes.push(p);
  let count=0,zero=0,witness=0,all=[],directCount=0; const types=[0,0,0];
  for(const p of primes){
    if([5,7,73].includes(p))continue;
    const mod=a=>(a%p+p)%p;
    function pow(a,e){e=BigInt(e);let b=1;for(;e;e>>=1n,a=mod(a*a))if(e&1n)b=mod(b*a);return b}
    const inv=a=>{if(!mod(a))throw Error("zero inverse");return pow(mod(a),p-2)};
    const div=(a,b)=>mod(a*inv(b));
    const roots=[];for(let a=0;a<p;a++)if(!mod(3*a**3+4*a*a+6*a+12))roots.push(a);
    const type=roots.length;if(![0,1,3].includes(type))throw Error("bad type");
    types[type===3?2:type]++;
    function mul(a,b){const c=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);for(let i=4;i>=3;i--)for(let j=0;j<3;j++)c[i-3+j]=mod(c[i-3+j]-c[i]*div([12,6,4][j],3));return c.slice(0,3)}
    function power(e){let a=[0,1,0],b=[1,0,0];for(;e;e>>=1n,a=mul(a,a))if(e&1n)b=mul(b,a);return b}
    function norm(v){const a=v,b=mul(v,[0,1,0]),c=mul(v,[0,0,1]);return mod(a[0]*(b[1]*c[2]-b[2]*c[1])-b[0]*(a[1]*c[2]-a[2]*c[1])+c[0]*(a[1]*b[2]-a[2]*b[1]))}
    function res(a,b){function trim(x){while(x.length&&!x.at(-1))x.pop();return x}let r=1;a=trim(a);b=trim(b);while(b.length>1){const m=a.length-1,n=b.length-1,c=a.slice(),iv=inv(b.at(-1));const terms=b.map((v,j)=>[v,j]).filter(([v])=>v);while(c.length>=b.length){const k=c.length-b.length,t=mod(c.at(-1)*iv);for(const [v,j] of terms)c[j+k]=mod(c[j+k]-t*v);trim(c)}if(!c.length)return 0;r=mod(r*pow(b.at(-1),m-c.length+1)*(m*n%2?-1:1));a=b;b=c}return b.length?mod(r*pow(b[0],a.length-1)):0}
    let every=true;
    for(let e=1;e<=6;e++){
      const q=BigInt(p)**BigInt(e),n=(2n*q+1n)**2n;
      const v=power(n);v[0]=mod(v[0]-1);
      const actual=div(norm(v),norm([p-1,1,0]));
      let expected;
      if(type===3||type===1&&e%2===0||type===0&&e%3===0)expected=div(203832571%p,pow(3,8));
      else if(type===0)expected=div(1451327%p,45);
      else {const a=roots[0],t=div(-4,a),s=mod(-div(4,3)-a);expected=div(mod((pow(a,9)-1)*mod(pow(t,9)-pow(t,4)*s+1)), -div(25,3))}
      if(actual!==expected)throw Error(`mismatch ${p},${e}: ${actual},${expected}`);
      count++; if(!actual)zero++;const w=pow(actual,(p-1)/2)===p-1;witness+=w;every&&=w;
      if(e===1&&p<=31){const N=Number(n),Q=p*p,A=Array(N+1).fill(0);for(let j=1;j<=N;j++)if(j%Q===0)A[j]=inv(j/Q);const direct=res(Array(N).fill(1),A);if(direct!==mod(pow(inv(4),n-1n)*expected))throw Error("full-degree mismatch");directCount++}
    }
    if(every)all.push(p);
  }
  return {limit,checks:count,zero,witness,types,directCount,allExponentPrimes:all};
}
if(require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]||2000))));
