// Exact BigInt replay; no external packages. Node.js: node this-file.js
function check(){
 const ps=[103,107,131,139,151,163,179,191,199], expected=[63,3,7,3,7,74,3,3,11];
 const mod=(a,m)=>(a%m+m)%m;
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
 function inv(a,m){let x=1n,y=0n,b=m;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return mod(x,m)}
 function pow(a,b,m){let z=1n;a=mod(a,m);while(b){if(b&1n)z=z*a%m;a=a*a%m;b>>=1n}return z}
 function assert(v){if(!v)throw Error("assertion")}
 function bin(n,k){let v=1n;for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);return v}
 const cache=new Map();
 function U(N,p,K){
  const M=p**BigInt(K), B=N/p,r=N%p, key=p+":"+K;
  if(!cache.has(key)){let c=[];for(let j=0;j<K;j++){let v=0n;for(let s=1n;s<p;s++)v+=pow(inv(s,M),BigInt(j+1),M);c.push(v%M)}cache.set(key,c)}
  const c=cache.get(key), S=[];let v=0n;
  for(let j=0;j<K;j++){let t=B**BigInt(j+1);for(let i=0;i<j;i++)t-=bin(j+1,i)*S[i];assert(t%BigInt(j+1)===0n);S.push(t/BigInt(j+1));v+=(-p)**BigInt(j)*S[j]*c[j]}
  for(let s=1n;s<=r;s++)v+=inv(B*p+s,M);
  return mod(v,M)
 }
 function H(n,p){let h=0,N=n;while(N>=p){N/=p;h++}const P=p**BigInt(h),M=P*p*p;let v=0n;for(let j=0;j<=h;j++)v+=p**BigInt(h-j)*U(n/p**BigInt(j),p,2+j);v=mod(v,M);assert(v%P===0n);return v/P}
 function tree(p){let buckets=new Map(),v=0n;for(let r=0n;r<p;r++){if(r)v=mod(v+inv(r,p),p);let k=v.toString();if(!buckets.has(k))buckets.set(k,[]);buckets.get(k).push(r)}
  let layer=buckets.get("0").filter(r=>r!==0n),count=0,depth=0;
  while(layer.length){assert(++depth<=30);const next=[];for(const a of layer){count++;const h=H(a,p);assert(h%p===0n);if(a%4n===3n && a%p!==0n){assert(h!==p*(p-1n));assert(h!==0n)}
   for(const r of buckets.get(mod(-h/p,p).toString())||[])next.push(a*p+r)}
   layer=next;
  }return [count,depth]}
 const primes=new Set();
 const C=[
 ["12644220593",3,"241597 3271 2^4"],
 ["281864588079748181323",3,"12644220593 54217 139 29 17 3 2"],
 ["366533551",6,"12157 67 5^2 3^2 2"],
 ["6198769702201342325166664078381",2,"281864588079748181323 366533551 5 3 2^2"],
 ["140296767067462385248181758419325329763",2,"6198769702201342325166664078381 383 67 7^2 3^2 2"],
 ["3110651",2,"62213 5^2 2"],
 ["5006069",2,"17627 71 2^2"],
 ["4949143",6,"401 17 11^2 3 2"],
 ["19796573",2,"4949143 2^2"],
 ["86867441510293",2,"19796573 121889 3^2 2^2"],
 ["26944384561449367965569",6,"86867441510293 2861 11^2 7 2^7"],
 ["45658337414758411992375293261",2,"26944384561449367965569 439 193 5 2^2"],
 ["3615743",5,"139067 13 2"],
 ["106015751",14,"10343 41 5^3 2"],
 ["23157287",5,"13967 829 2"],
 ["27649800679",3,"23157287 199 3 2"],
 ["702083738841169",14,"27649800679 23^2 3 2^4"],
 ["30061532271200771680373",2,"702083738841169 3877 251 11 2^2"],
 ["22077941",2,"9769 113 5 2^2"],
 ["8028075716879903632851071035307329",13,"30061532271200771680373 22077941 7 3^3 2^6"],
 ["1020667",2,"170111 3 2"],
 ["10945182029153565160089350748875658206996051013021439",3,"8028075716879903632851071035307329 1020667 853 229 137 59 47 3^2 2"],
 ["5355107",2,"6991 383 2"],
 ["40146193",5,"30977 3^4 2^4"],
 ["3438776323",3,"19919 139 23 3^3 2"],
 ["2307982872049973",2,"3438776323 12907 13 2^2"],
 ["6698996796769",22,"3407 541 131 17^2 3 2^5"],
 ["502729369534587484178536424952769571",2,"2307982872049973 6698996796769 521 79^2 5 2"],
 ["41375632571435619122861904846462841232443",14,"502729369534587484178536424952769571 43 29 11 3 2"],
 ["201562549",2,"4817 317 11 3 2^2"],
 ["137039171",2,"6029 2273 5 2"],
 ["1261177",10,"7507 7 3 2^3"],
 ["11530954013595413823011022769277064657070141773994116447622898153",3,"41375632571435619122861904846462841232443 201562549 137039171 1261177 2^3"]
 ];
 const cert=new Map(C.map(([n,a,f])=>[BigInt(n),[BigInt(a),f]]));
 function prime(n){if(primes.has(n))return;assert(n>=2n);if(n<1000000n){for(let d=2n;d*d<=n;d++)assert(n%d!==0n)}else{assert(cert.has(n));let [a,f]=cert.get(n),F=1n;assert(pow(a,n-1n,n)===1n);for(let s of f.split(" ")){let [q,e="1"]=s.split("^");q=BigInt(q);prime(q);F*=q**BigInt(e);assert(gcd(pow(a,(n-1n)/q,n)-1n,n)===1n)}assert((n-1n)%F===0n && F*F>n)}primes.add(n)}
 const results=[];let count=0;
 for(let i=0;i<ps.length;i++){let p=BigInt(ps[i]);prime(p);let [n,d]=tree(p);assert(n===expected[i]);count+=n;results.push([ps[i],n,d])}
 const cases=[
 [103,"659 1637 140296767067462385248181758419325329763",61,3721,7],
 [107,"114713 3110651 5006069 45658337414758411992375293261",71,5041,31],
 [151,"3615743 106015751 10945182029153565160089350748875658206996051013021439",89,7921,59],
 [179,"5355107 40146193 11530954013595413823011022769277064657070141773994116447622898153",23,12167,20]
 ];
 let reverse=[];
 for(let [pp,fs,ll,QQ,uu] of cases){let p=BigInt(pp),N=0n,D=1n;for(let k=1n;k<=p;k++){N=N*k+D;D*=k;let g=gcd(N,D);N/=g;D/=g}let P=1n;for(let s of fs.split(" ")){let q=BigInt(s);prime(q);P*=q;if(q!==p && q%4n===3n && pow(q,(p-1n)/2n,p)===p-1n){let r=mod(N+q*D,q*q);assert(r!==0n);reverse.push([pp,s,r.toString()])}}assert(P===N);
 let l=BigInt(ll),Q=BigInt(QQ),n=p*p;prime(l);let z=Q;while(z%l===0n)z/=l;assert(z===1n && Q>=l && l!==p && 2n*Q<=n && n<3n*Q && n<l*Q);let u=mod(n*(pow(2n,n,l)+1n)*inv(3n,l),l);assert(u===BigInt(uu) && pow(u,(l-1n)/2n,l)===l-1n)}
 return {results,count,reverse,certifiedPrimes:primes.size};
}
console.log(JSON.stringify(check(),null,2));
