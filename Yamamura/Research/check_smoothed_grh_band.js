// Local and numerical controls for the smoothed GRH criterion.
// No numerical zero computations and no verification of RH/GRH.
function assert(x,m){if(!x)throw Error(m)}
function pow(a,e,p){let z=1n;a%=p;while(e){if(e&1n)z=z*a%p;a=a*a%p;e>>=1n}return z}
function primes(N){let c=new Uint8Array(N+1),a=[];for(let p=2;p<=N;p++)if(!c[p]){a.push(p);if(p*p<=N)for(let j=p*p;j<=N;j+=p)c[j]=1}return a}
function divisors(n){let a=[];for(let d=1;d*d<=n;d++)if(n%d===0){a.push(d);if(d*d!==n)a.push(n/d)}return a}
const ps=primes(501*501/2|0);
let pairs=0,zeros=0,bands=0;
for(let s=5;s<=501;s+=2){
 const n=s*s,ds=divisors(n);assert(ds.length<=3*Math.pow(n,.25),"tau");
 for(let e=1;e<=6;e++){
  let a=Math.pow(n/3,1/e),b=Math.pow(n/2,1/e);
  if(a<3)break;
  let S=0;
  for(const p of ps){
   if(p>b+1)break;
   const q=BigInt(p)**BigInt(e);
   if(p<=3||2n*q>=BigInt(n)||3n*q<=BigInt(n))continue;
   pairs++;
   if(pow(2n,BigInt(n),BigInt(p))===BigInt(p-1)){S+=Math.log(p);zeros++}
  }
  const bound=ds.reduce((t,r)=>t+Math.min(r*Math.log(3),b*Math.log(b)/(2*r)),0);
  assert(S<=bound+1e-9,"singular bound");bands++;
 }
}
const h=Math.log(1.5)/2;
const c=h/(2*Math.pow(6,.25));
assert(c>0.064&&c<0.065,"asymptotic c");
const N=1e12;
const ratio=(12+4*Math.log(N))/Math.sqrt(N)+2/N+7*Math.sqrt(Math.log(N))/Math.pow(N,.25);
assert(ratio<.039375,"cutoff");
assert(ps.filter(p=>25/3<p&&p<25/2).join(",")==="11","n25 band");
assert(pow(2n,25n,11n)===10n,"n25 singular");
console.log({pairs,zeros,bands,c,ratio});
