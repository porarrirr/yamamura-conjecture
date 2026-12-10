
const buildMonomial=(p0,T)=>{
 const p=BigInt(p0),M=p**BigInt(T);check(T<p0,'ordinary factorials must be units');
 let v=0n,V=[v];
 for(let i=0;i<T;i++){for(let r=1;r<p0;r++)v=(v+inv(BigInt(p0*i+r),M))%M;V.push(v);}
 const C=Array(T+1).fill(0n);let F=[1n],fact=1n;
 for(let j=0;j<=T;j++){
  const a=V[0]*fact%M;
  for(let i=0;i<F.length;i++)C[i]=(C[i]+a*F[i])%M;
  V=V.slice(1).map((z,i)=>mod(z-V[i],M));
  if(j<T){
   fact=fact*inv(BigInt(j+1),M)%M;
   F=Array.from({length:F.length+1},(_,i)=>mod((F[i-1]??0n)-BigInt(j)*(F[i]??0n),M));
  }
 }
 let t0=-1,data=null;
 return {eval:(n,t,ct)=>{
  if(t!==t0){t0=t;data=C.slice(0,t+1).map(z=>z%ct);for(let j=t+1;j<=T;j++)check(C[j]%ct===0n,'high monomial coefficient vanishes');}
  let z=0n;const x=n%ct;for(let j=t;j>=0;j--)z=(z*x+data[j])%ct;return z;
 }};
};'use strict';

const buildNewton=(p0,T)=>{
 const p=BigInt(p0),M=p**BigInt(T),P=Array.from({length:T+1},(_,j)=>p**BigInt(j));
 let v=0n,values=[v];
 for(let i=0;i<T;i++){
  for(let r=1;r<p0;r++)v=(v+inv(p*BigInt(i)+BigInt(r),M))%M;
  values.push(v);
 }
 let diff=values.slice(),co=[];
 while(diff.length){
  co.push(diff[0]);
  diff=diff.slice(1).map((z,i)=>mod(z-diff[i],M));
 }
 const vu=(a)=>{let v=0;while(a%p===0n){a/=p;v++;}return [v,a];};
 const du=[null];for(let j=1;j<=T;j++){const [v,u]=vu(BigInt(j));du.push([v,inv(u,M)]);}
 const cached=new Map();
 return {co,eval:(n,t,ct=P[t])=>{
  if(!cached.has(t))cached.set(t,Array.from({length:t+1},(_,j)=>[(du[j]?.[1]??0n)%ct,co[j]%ct]));
  const cs=cached.get(t);let z=cs[0][1],b=1n,v=0;
  for(let j=1;j<=t;j++){
   const k=n-BigInt(j-1);if(k<=0n)break;
   const [d,l]=vu(k);v+=d-du[j][0];
   check(v>=0,'binomial valuation nonnegative');
   b=b*(l%ct)*cs[j][0]%ct;
   if(v<t&&cs[j][1])z=(z+(b*P[v]%ct)*cs[j][1])%ct;
  }
  return z;
 }};
};

const check=(z,s)=>{if(!z)throw Error(s);};
const mod=(a,m)=>(a%m+m)%m;
const inv=(a,m)=>{
 let b=m,u=1n,v=0n;a=mod(a,m);
 while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}
 check(a===1n,'inverse unit');return mod(u,m);
};
const valuation=(a,p,cap)=>{if(a===0n)return cap;let i=0;while(a%p===0n){a/=p;i++;}return i;};
const sqRoot=n=>{
 if(n<=1n)return n;
 let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 while(true){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}
};
const isSquare=n=>{const r=sqRoot(n);return r*r===n;};
const harmonicTree=(p0,T,method='powers',record=false)=>{
 const p=BigInt(p0),P=Array.from({length:T+1},(_,i)=>p**BigInt(i));
 const weights=method!=='powers'?null:Array.from({length:T},(_,k)=>{
  if(k===0)return [1n];const a=[1n];
  // j! * Stirling(k,j); recurrence D_(k+1,j)=j(D_(k,j)+D_(k,j-1)).
  for(let k0=0;k0<k;k0++){for(let j=k0+1;j>=1;j--)a[j]=BigInt(j)*((a[j]??0n)+(a[j-1]??0n));a[0]=0n;}
  return a;
 });
 const coeff=new Map();
 const getCoeff=t=>{
  if(coeff.has(t))return coeff.get(t);
  const m=P[t],v=Array(t).fill(0n);
  for(let j=1;j<p0;j++){
   const u=inv(BigInt(j),m);let c=u;
   for(let k=0;k<t;k++){v[k]=mod(v[k]+c,m);c=c*u%m;}
  }
  for(let k=0;k<t;k++)v[k]=mod(v[k]*(k%2?-P[k]:P[k]),m);
  coeff.set(t,v);return v;
 };
 const block=(n,t)=>{
  const m=P[t],co=getCoeff(t),bin=[1n];
  for(let j=1;j<=t;j++)bin[j]=bin[j-1]*(n-BigInt(j-1))/BigInt(j);
  let u=0n;
  for(let k=0;k<t;k++)if(co[k]){
    let v=0n;for(let j=0;j<=k;j++)v+=weights[k][j]*bin[j+1];
    u=mod(u+co[k]*mod(v,m),m);
  }
  return u;
 };
 const N=method==='newton'?buildNewton(p0,T):method==='monomial'?buildMonomial(p0,T):null;
 const entries=[],work=[];let H=0n,cells=p0-1;
 for(let r=1;r<p0;r++){
  H=mod(H+inv(BigInt(r),P[T]),P[T]);
  if(H%p===0n)work.push([BigInt(r),H,T,1]);
 }
 const residueBuckets=Array.from({length:p0},()=>[]);let W=0n;
 for(let r=0;r<p0;r++){if(r)W=(W+inv(BigInt(r),p))%p;residueBuckets[Number(W)].push(r);}
 let max=0n,levels=[],vmax=0,minPrecision=T, vp2=[],squares=[];
 for(let i=0;i<work.length;i++){
  const [n,h,t,d]=work[i];if(t<4)return {p:p0,exhausted:true,partial:work.length};
  minPrecision=Math.min(minPrecision,t); max=n>max?n:max;
  levels[d-1]=(levels[d-1]||0)+1;
  const v=valuation(h,p,t);check(v<t,'need more precision to classify valuation');if(record)entries.push([String(n),v]);
  vmax=Math.max(vmax,v); if(v>=2)vp2.push([String(n),v]);
  if(isSquare(n))squares.push([String(n),v]);
  const bucket=residueBuckets[Number(mod(-h/p,p))];
  cells+=p0;if(!bucket.length)continue;
  const q=P[t-1];let z=mod(h/p+(N?N.eval(n,t-1,q):block(n,t-1)),q);
  const pn=p*n,R=bucket.at(-1),values=Array.from({length:R+1},(_,j)=>j?(pn+BigInt(j))%q:1n),pref=[1n],V=[0n];
  for(let r=1;r<=R;r++)pref[r]=(pref[r-1]*values[r])%q;
  let reciprocal=inv(pref[R],q);
  for(let r=R;r>0;r--){V[r]=reciprocal*pref[r-1]%q;reciprocal=reciprocal*values[r]%q;}
  for(let r=0,j=0;r<=R;r++){
   if(r)z=(z+V[r])%q;
   if(r===bucket[j]){check(z%p===0n,'pruning identity');work.push([pn+BigInt(r),z,t-1,d+1]);j++;}
  }
 }
 return {p:p0,cells,positive:work.length,max:String(max),levels,vmax,minPrecision,vp2,squares,entries};
};

const pureCase=(p0,N,a)=>{
 const p=BigInt(p0),n=N*p0**a;let e=0;while(p0**(e+1)<=n)e++;
 const precision=e+8,M=p**BigInt(precision);
 const coeff=(k)=>{
  let z=BigInt(k),v=e;while(z%p===0n){z/=p;v--;}
  const w=p**BigInt(v);return w*inv(z,M/w)%M;
 };
 let id=p**BigInt(e);
 for(let k=1;k<=n;k++)id=(id+coeff(k))%M;
 const u=valuation(id,p,precision)-e+a,rows=[];
 for(let b=1;b<=a;b++){
  const d=p0**b,L=d/p0,q=d-L,F=Array(d).fill(0n);F[0]=p**BigInt(e);
  for(let k=1;k<=n;k++)F[k%d]=(F[k%d]+coeff(k))%M;
  for(let j=q;j<d;j++)for(let k=0;k<p0-1;k++)F[j%L+k*L]=mod(F[j%L+k*L]-F[j],M);
  // Now F represents the normalized value by a polynomial in theta.
  // Substitute theta=1+pi. The reduced polynomial still has degree < phi(p^b).
  const B=Array(q).fill(0n);
  for(let i=0;i<q;i++){
   let c=1n;
   for(let j=0;j<=i;j++){B[j]=mod(B[j]+F[i]*c,M);c=c*BigInt(i-j)/BigInt(j+1);}
  }
  const vv=B.map((v,i)=>q*valuation(v,p,precision)+i);
  const w=Math.min(...vv);check(w<q*precision&&vv.indexOf(w)===vv.lastIndexOf(w),'unique direct cyclotomic depth');
  const t=Math.min(q*(u-a+e),q*(e+a-2*b+1)+L);
  check(w===t,'direct uniformizer fold vs all-level formula');
  rows.push([b,w,w%2]);
 }
 return {p:p0,N,a,n,u,rows};
};

const prime=p=>{if(!Number.isInteger(p)||p<2)return false;for(let q=2;q*q<=p;q++)if(p%q===0)return false;return true;};
const s83=()=>harmonicTree(83,346,'newton');
const s127=()=>harmonicTree(127,155,'newton');
const small=()=>{
 const a=harmonicTree(11,40,'newton',true),b=harmonicTree(11,40,'powers',true);
 check(JSON.stringify(a)===JSON.stringify(b),'two complete independent J11 evaluations');
 check(a.positive===638&&a.max==='1011849771855214912968404217247'&&a.squares.length===0,'Boyd J11 and square scan');
 check(a.vp2.filter(z=>z[1]===3).map(z=>z[0]).join(',')==='848,9338,10583,3546471722268916272','four depth-three cases');
 const r=s127();check(r.positive===3515&&r.levels.length===145&&!r.squares.length,'complete J127');
 const out=[];
 for(const t of [[11,7,2],[11,1,2],[3,7,2],[5,4,2],[7,6,2]])out.push(pureCase(...t));
 check(JSON.stringify(out[0].rows)==='[[1,31,1],[2,121,1]]'&&out[0].u===4,'actual doubly wild cancellation');
 console.log(JSON.stringify({completeJ11:a.positive,completeJ127:r.positive,actualCancellation847:out[0]}));
};
const preferred=(p,t)=>harmonicTree(p,t,t<p?'monomial':'newton');
const survey=(lo,hi,excluded,first=40)=>{
 const rows=[];
 for(let p=lo;p<=hi;p++)if(p>2&&prime(p)&&!excluded.includes(p)){
  let a;
  if(p===83)a=s83();
  else if(p===127)a=s127();
  else if(p===661)a=preferred(p,184);
  else {a=preferred(p,first);for(const t of [82,155,350])if(a.exhausted)a=preferred(p,t);}
  check(!a.exhausted,'incomplete p='+p);
  const squares=a.squares.filter(q=>BigInt(q[0])%2n===1n);
  check(squares.every(q=>q[1]===1),'odd-square boundary at p='+p);
  rows.push([p,a.positive,a.cells,a.levels.length,squares]);
 }
 const out={lo,hi,excluded,count:rows.length,positive:rows.reduce((z,a)=>z+a[1],0),cells:rows.reduce((z,a)=>z+a[2],0),squareRows:rows.filter(q=>q[4].length)};
 console.log(JSON.stringify(out));return out;
};
small();
for(const p of [109,227,439]){
 const a=harmonicTree(p,82,'newton',true),b=harmonicTree(p,82,'monomial',true);
 check(JSON.stringify(a)===JSON.stringify(b),'full monomial/Newton comparison at '+p);
}
if(typeof process!=='undefined'){
 const args=process.argv;
 if(args.includes('--survey')){
  const q=survey(3,547,[397]);
  check(q.count===99&&q.positive===54385&&q.cells===6305285,'survey count');
  check(JSON.stringify(q.squareRows.map(x=>[x[0],x[4]]))==='[[109,[["25",1]]],[227,[["5041",1]]],[439,[["225",1]]]]','odd-square positive nodes');
 }

 if(args.includes('--extended')){
  const q=survey(548,997,[],42);
  check(q.count===67&&q.positive===15502&&q.cells===10909072&&!q.squareRows.length,'extension counts');
 }
 

 if(args.includes('--more')){
  const q=survey(998,1379,[1277]);
  check(q.count===51&&q.positive===18373&&q.cells===21961099&&JSON.stringify(q.squareRows.map(a=>[a[0],a[4]]))==='[[1289,[["225",1]]]]','upper extension counts');
 }
 if(args.includes('--prime')){
   const i=args.indexOf('--prime'),p=Number(args[i+1]),t=Number(args[i+2]);
   check(p>2&&prime(p)&&t>=4&&t<=2000,'prime and precision');
   console.log(JSON.stringify(harmonicTree(p,t,'newton')));
 }
}

const septadicCheck=()=>{
 const mod7=x=>Number(mod(BigInt(x),7n));
 const mob=d=>{let s=1;for(let p=2;p*p<=d;p++)if(d%p===0){d/=p;s=-s;if(d%p===0)return 0;}return d>1?-s:s;};
 const pow=(a,b)=>{let z=1;while(b){if(b%2)z=z*a%7;a=a*a%7;b=Math.floor(b/2);}return z;};
 const divs=n=>{const a=[];for(let d=1;d*d<=n;d++)if(n%d===0){a.push(d);if(d*d!==n)a.push(n/d);}return a;};
 const evalPhi=(d,x)=>{let z=1;for(const k of divs(d)){const t=mob(d/k),w=mod7(pow(x,k)-1);
   check(w!==0,'odd conductor at order six');if(t)z=z*(t>0?w:Number(inv(BigInt(w),7n)))%7;
 }return z;};
 const monos=[[6,1]];let small=0,all=0;
 // Independently construct Phi_d modulo 7 from X^d-1 for d <= 189.
 for(let d=1;d<=189;d++){
  const A=Array(d+1).fill(0);A[0]=6;A[d]=1;let a=A;
  for(const e of divs(d).filter(e=>e<d).sort((x,y)=>x-y)){
   const b=monos[e],q=Array(a.length-b.length+1).fill(0);
   for(let j=q.length-1;j>=0;j--){const k=a[j+b.length-1];q[j]=k;for(let i=0;i<b.length;i++)a[i+j]=mod7(a[i+j]-k*b[i]);}
   check(a.every(x=>x===0),'exact cyclotomic division');a=q;
  }
  monos[d]=a;
  if(d%2&&d>1)for(const x of [3,5]){let z=0;for(let i=a.length-1;i>=0;i--)z=mod7(z*x+a[i]);check(z===evalPhi(d,x),'independent resultant evaluation');small++;}
 }
 for(const n of [189,441,1750329,1750329*49])for(const d of divs(n))if(d>1)for(const x of [3,5]){
  check((pow(evalPhi(d,x),3)===6)===(d===3),'lone conductor 3');
  all++;
 }
 console.log(JSON.stringify({septadicSmall:small,septadicTowerCells:all}));
};
septadicCheck();


const exactGcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const gcdProduct=xs=>{let a=xs;while(a.length>1){const b=[];for(let i=0;i<a.length;i+=2)b.push(a[i]*(a[i+1]??1n));a=b;}return a[0]??1n;};
const smallSquareSearch=(maxRoot,B)=>{
 const yes=new Uint8Array(B+1);yes.fill(1,2);
 for(let p=2;p*p<=B;p++)if(yes[p])for(let k=p*p;k<=B;k+=p)yes[k]=0;
 const ps=[];for(let p=3;p<=B;p+=2)if(yes[p])ps.push(BigInt(p));
 const M=gcdProduct(ps);
 const merge=([a,b],[x,y])=>{const g=exactGcd(b,y),u=y/g,v=b/g,A=a*u+x*v,t=exactGcd(A,g);return [A/t,b*u/t];};
 const segment=(lo,hi)=>{if(hi-lo===1)return [1n,BigInt(lo)];const md=(lo+hi)>>1;return merge(segment(lo,md),segment(md,hi));};
 let h=[0n,1n],last=0;const hits=[],ones=[];let cells=0;
 for(let s=1;s<=maxRoot;s+=2){const n=s*s;h=merge(h,segment(last+1,n+1));last=n;
  const g=exactGcd(h[0],M),r=exactGcd(h[0]/g,g);
  if(r!==1n)hits.push([n,ps.filter(p=>r%p===0n).map(String)]);
  cells++;
 }
 return {B,maxRoot,cells,primes:ps.length,hits};
};
if(typeof process!=='undefined'&&process.argv.includes('--small-window')){
 const q=smallSquareSearch(201,100000);
 check(q.primes===9591&&q.cells===101&&!q.hits.length,'exact rational small-square window');
 console.log(JSON.stringify(q));
}