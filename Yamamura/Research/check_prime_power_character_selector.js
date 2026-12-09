
'use strict';
// Exact factorization-free batch selector; Node.js or hosted V8.
const MAX=1600, mu=Array(MAX+1).fill(0), oddL=[1n], F=new Map(), L=new Map(), PR=new Map();
mu[1]=1;for(let i=1;i<=MAX;i++)if(mu[i])for(let j=i+i;j<=MAX;j+=i)mu[j]-=mu[i];
function ok(c,m){if(!c)throw Error(m)}
const mod=(a,m)=>(a%m+m)%m;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
function pow(a,n,p){let r=1n%p;for(;n;n>>=1n,a=a*a%p)if(n&1n)r=r*a%p;return r}
function inverse(a,m){
 let x=m,y=mod(a,m),u=0n,v=1n;
 while(y){const q=x/y;[x,y]=[y,x-q*y];[u,v]=[v,u-q*v]}
 ok(x===1n,'inverse');return mod(u,m);
}
function root(x,e){
 if(x<=1n)return x;
 let lo=0n,hi=1n<<BigInt(Math.ceil(x.toString(2).length/e)),E=BigInt(e);
 while(hi-lo>1n){const m=(hi+lo)>>1n;if(m**E<=x)lo=m;else hi=m}
 return hi**E<=x?hi:lo
}
const exact=(a,b)=>{ok(a%b===0n,'exact quotient');return a/b};
function fm(x,a,M){
 const k=[x,a,M].join(',');
 if(!F.has(k)){let z=1n;for(let i=a;i<=x;i+=M)z*=BigInt(i);F.set(k,z)}
 return F.get(k)
}
function lm(x,a,M){
 if(x<2)return 1n;const k=[x,a,M].join(',');
 if(!L.has(k)){let u=1n,v=1n;
  for(let r=1;r<=x;r+=2)if(mu[r]){
   const b=Number(BigInt(a)*inverse(BigInt(r),BigInt(M))%BigInt(M));
   const w=fm(Math.floor(x/r),b,M);
   if(mu[r]>0)u*=w;else v*=w;
  }
  L.set(k,exact(u,v));
 }
 return L.get(k)
}
function primeProduct(x,a,M){
 ok(x<=MAX,'cutoff');
 if(x<3)return 1n;const k=[x,a,M].join(',');
 if(!PR.has(k)){let u=1n,v=1n;
  for(let j=1;2**j<=x;j++)if(mu[j]){
   const y=Number(root(BigInt(x),j));if(y<3)continue;
   let w=1n;
   if(j===1)w=lm(y,a,M);
   else for(let b=1;b<M;b+=2)if(pow(BigInt(b),BigInt(j),BigInt(M))===BigInt(a))w*=lm(y,b,M);
   if(mu[j]>0)u*=w;else v*=w;
  }
  PR.set(k,exact(u,v));
 }
 return PR.get(k)
}
function lcmOdd(n){
 for(let i=oddL.length;i<=n;i++){
  let x=BigInt(i);while(!(x&1n))x>>=1n;
  oddL.push(oddL.at(-1)/gcd(oddL.at(-1),x)*x);
 }
 return oddL[n]
}
function add(a,b,M){return a.map((x,i)=>(x+b[i])%M)}
function mul(a,b,K,M){
 const k=a.length,r=Array(2*k-1).fill(0n);
 for(let i=0;i<k;i++)for(let j=0;j<k;j++)r[i+j]=(r[i+j]+a[i]*b[j])%M;
 for(let j=r.length-1;j>=k;j--)for(let i=0;i<k;i++)r[j-k+i]=mod(r[j-k+i]-r[j]*K[i],M);
 return r.slice(0,k)
}
function det(a){
 let d=1n,sgn=1n;
 for(let i=0;i<a.length-1;i++){
   let j=i;while(j<a.length&&a[j][i]===0n)j++;
   if(j===a.length)return 0n;
   if(j!==i){[a[i],a[j]]=[a[j],a[i]];sgn=-sgn}
   const z=a[i][i];for(let u=i+1;u<a.length;u++)for(let v=i+1;v<a.length;v++)
    a[u][v]=exact(z*a[u][v]-a[u][i]*a[i][v],d);
   for(let u=i+1;u<a.length;u++)a[u][i]=0n;d=z;
 }
 return sgn*a.at(-1).at(-1)
}
function batchSeed(n,m,D){
 if(m===2)return exact(pow(2n,n,3n*D)+1n,3n)%D;
 const k=m-1,K=Array.from({length:k},(_,i)=>BigInt(m)*inverse(BigInt(i+1),D)%D);
 const unit=Array(k).fill(0n);unit[0]=1n;
 const X=Array(k).fill(0n);X[1]=1n;
 function geo(j){
   if(!j)return [Array(k).fill(0n),unit];
   let [a,b]=geo(j>>1n);a=add(a,mul(a,b,K,D),D);b=mul(b,b,K,D);
   if(j&1n){a=add(a,b,D);b=mul(b,X,K,D)}return [a,b]
 }
 let [a]=geo(n),v=a,columns=[];
 for(let i=0;i<k;i++){columns.push(v);v=mul(v,X,K,D)}
 return mod(det(columns),D);
}
function row(n,m,e,t,l,u){
 const a=1+2**t,M=2**(t+1);
 const D=exact(primeProduct(u,a,M),primeProduct(l,a,M));
 if(D===1n)return {D,W:1n,S:0n,Z:1n};
 const S=batchSeed(n,m,D),Z=gcd(D,S);
 const W=gcd(D,pow(S,lcmOdd(u)<<BigInt(t-1),D)+1n);
 return {D,W,S,Z};
}
function choose(n,m,e){
 const lo=Math.max(2,m,Number(root(n/BigInt(m+1),e))),hi=Number(root(n/BigInt(m),e));
 if(hi>MAX||hi<=lo)return null;
 for(let t=1;2**t+1<=hi;t++){
  const {W}=row(n,m,e,t,lo,hi);if(W===1n)continue;
  let l=lo,r=hi;const a=1+2**t,M=2**(t+1);
  while(r-l>1){
   const z=(r+l)>>1,I=exact(primeProduct(z,a,M),primeProduct(l,a,M));
   if(gcd(W,I)>1n)r=z;else l=z;
  }
  ok(W%BigInt(r)===0n,'isolated local witness');
  return [r,e,t];
 }
 return null;
}

const nsieve=new Uint8Array(MAX+1);nsieve.fill(1,2);
for(let p=2;p*p<=MAX;p++)if(nsieve[p])for(let j=p*p;j<=MAX;j+=p)nsieve[j]=0;
const ps=Array.from(nsieve.keys()).filter(i=>nsieve[i]);
function nc(x,p){const r=pow(x%BigInt(p),(BigInt(p)-1n)/2n,BigInt(p));return r===0n?0:r===1n?1:-1}
const mm=(a,p)=>(a%p+p)%p;
const trim=a=>{while(a.length&&a.at(-1)===0)a.pop();return a};
function rem(a,b,p){a=trim(a.slice());const u=Number(inverse(BigInt(b.at(-1)),BigInt(p)));
 while(a.length>=b.length){const k=a.length-b.length,x=a.at(-1)*u%p;
  for(let i=0;i<b.length;i++)a[k+i]=mm(a[k+i]-x*b[i],p);trim(a);
 }return a
}
function res(a,b,p){if(!b.length)return 0;const m=a.length-1,n=b.length-1,c=m*n%2?-1:1;
 if(n===0)return Number(pow(BigInt(b[0]),BigInt(m),BigInt(p)));
 if(m<n)return mm(c*res(b,a,p),p);
 const h=rem(a,b,p);return h.length?mm(c*Number(pow(BigInt(b[n]),BigInt(m-h.length+1),BigInt(p)))*res(b,h,p),p):0
}
function direct(n,p,e){
 const P=p**e,G=Array(n).fill(1),A=Array(n+1).fill(0);
 for(let k=1;k<=n;k++){let h=k,v=P;while(h%p===0){h/=p;v/=p}
  A[k]=Number(BigInt(v)*inverse(BigInt(h),BigInt(p))%BigInt(p));
 }
 return nc(BigInt(res(G,trim(A),p)),p);
}
let productChecks=0;
for(let u=25;u<=MAX;u+=31)for(let t=1;2**t+1<=u;t++){
 const a=2**t+1,M=2**(t+1), expected=ps.filter(p=>p<=u&&p%M===a).reduce((z,p)=>z*BigInt(p),1n);
 ok(primeProduct(u,a,M)===expected,'AP prime product');productChecks++;
}
let unitChecks=0,smallRows=0,realRamified=null,singularChecks=0;
for(let s=3;s<=19;s+=2){
 const n=s*s;
 for(let m=2;m<=6;m++)for(let e=1;m*3**e<=n;e++){
  const l=Math.max(2,m,Number(root(BigInt(n)/BigInt(m+1),e))),u=Number(root(BigInt(n)/BigInt(m),e));
  for(let t=1;2**t+1<=u;t++){
    const a=2**t+1,M=2**(t+1), Q=ps.filter(p=>l<p&&p<=u&&p%M===a);
    const {D,W,Z}=row(BigInt(n),m,e,t,l,u);
    let v=1n,zero=1n;for(const p of Q){
     const ch=direct(n,p,e);unitChecks++;
     if(ch<0){v*=BigInt(p);if(s%p===0)realRamified=[s,p,m,e]}
     if(ch===0){zero*=BigInt(p);singularChecks++;}
    }
    ok(W===v&&Z===zero,'actual direct resultant witness set');smallRows++;
  }
 }
}
const ramified=row(1225n,3,3,1,6,7);
ok(ramified.W===7n&&direct(1225,7,3)===-1,'ramified square actual direct witness');
realRamified=[35,7,3,3];
const low=3n*(1n<<50n),h=7n*(1n<<49n);
let start=root(low-1n,2)+1n;start|=1n;
const controls=[];let seenEven=null;
for(let i=0;i<64;i++){
 const s=start+2n*BigInt(i),n=s*s;
 ok(n>=low&&n<h,'hard square');
 let witness=null;
 for(let e=5;e<=12&&!witness;e++)witness=choose(n,2,e);
 ok(witness!==null,'no batched witness');
 const [p,e,t]=witness,B=BigInt(p),P=B**BigInt(e);
 const S=exact(pow(2n,n,3n*B)+1n,3n);
 ok(nsieve[p]&&2n*P<=n&&n<3n*P&&nc(S,p)===-1,'direct selected witness');
 const l=Number(root(n/3n,e)),u=Number(root(n/2n,e));
 const Q=ps.filter(q=>l<q&&q<=u&&q%(2**(t+1))===1+2**t);
 const negatives=Q.filter(q=>nc(exact(pow(2n,n,3n*BigInt(q))+1n,3n),q)===-1);
 const w=negatives.reduce((v,q)=>v*BigInt(q),1n);
 ok(row(n,2,e,t,l,u).W===w,'whole batch direct comparison');
 if(!seenEven&&negatives.length>0&&negatives.length%2===0)seenEven={s:String(s),e,t,negatives};
 controls.push([String(s),p,e,t]);
}
ok(seenEven!==null,'parity cancellation control');
console.log(JSON.stringify({productChecks,unitChecks,smallRows,singularChecks,realRamified,range:[String(start),String(start+126n)],controls,maxWitness:Math.max(...controls.map(r=>r[1])),even:seenEven}));
