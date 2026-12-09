// Exact small-residue arithmetic; the band bridge is proved in the prose note.
(function checker(emit){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const pow=(a,b,m)=>{a=((a%m)+m)%m;let x=1;for(;b;b=Math.floor(b/2),a=a*a%m)if(b%2)x=x*a%m;return x};
 const order=(a,m)=>{let x=a%m,k=1;while(x!==1){x=x*a%m;k++;if(k>m)throw Error("order")}return k};
 const check=(b,msg)=>{if(!b)throw Error(msg)};
 let comparisons=0, involutions=0, actual=0;
 const configs=[[11,5],[19,9],[131,65],[2731,13],[43691,17],[443,221]];
 const cases=[[11,5,[[19,1],[379,1]],51854401,7,0],[131,65,[[31,1],[83,1]],6620329,3,0],[131,65,[[3,3],[1061,1]],820650609,4,1],[11,5,[[3,1],[19,1]],3249,3,1]];
 function model(p,r,qs,as){
   check(order(p-2,p)===r,"order");
   const f=t=>{const y=(pow(p-2,t,p)-1+p)%p;check(y!==0,"nonunit");const norm=y*pow(p-3,p-2,p)%p;return pow(norm,(p-1)/2,p)===1?0:1};
   const value=a=>a.reduce((v,e,i)=>v*pow(qs[i],e,r)%r,1);
   const tuples=[];function gen(a){if(a.length===qs.length){tuples.push(a);return}for(let j=0;j<=2*as[a.length];j++)gen([...a,j])}gen([]);
   tuples.sort((a,b)=>a.reduce((x,y)=>x+y,0)-b.reduce((x,y)=>x+y,0));
   const bits=new Map(),blocks=Array(2**qs.length).fill(0);
   for(const a of tuples){let c=f(value(a));for(const b of tuples){if(b.every((v,i)=>v<=a[i])&&b.some((v,i)=>v<a[i]))c^=bits.get(b.join(","));}bits.set(a.join(","),c);const mask=a.reduce((m,v,i)=>m+(v?2**i:0),0);blocks[mask]^=c}
   const xs=qs.map((q,i)=>pow(q,2*as[i],r));
   for(let S=1;S<blocks.length;S++){let c=0;for(let T=S;;T=(T-1)&S){let t=1;for(let i=0;i<xs.length;i++)if(T&(1<<i))t=t*xs[i]%r;c^=f(t);if(!T)break}check(c===blocks[S],"block identity");comparisons++;if(xs.some((x,i)=>x===1&&(S&(1<<i))))check(c===0,"identity");if((S&(S-1))&&xs.some((x,i)=>x===r-1&&(S&(1<<i))))check(c===0,"antipodal");}
   check(blocks.reduce((x,y)=>x^y,0)===f(value(as.map(a=>2*a))),"total");
   return {blocks,bits:[...bits.values()],xs,total:blocks.reduce((x,y)=>x^y,0)}
 }
 for(const [p,r] of configs){const units=Array.from({length:r-1},(_,i)=>i+1).filter(x=>gcd(x,r)===1);
   for(let j=0;j<80;j++){let qs=[units[j%units.length],units[(j*7+2)%units.length],units[(j*13+5)%units.length]];model(p,r,qs,[1+j%3,1+(j>>1)%3,1+(j>>2)%2])}
   const inv=units.filter(x=>x*x%r===1);
   const f=t=>pow(((pow(p-2,t,p)-1+p)%p)*pow(p-3,p-2,p)%p,(p-1)/2,p)===1?0:1;
   for(const x of inv)for(const y of inv)for(const z of inv){let counts=new Map();for(let mask=0;mask<8;mask++){let t=1;for(const [i,v] of [x,y,z].entries())if(mask&(1<<i))t=t*v%r;counts.set(t,(counts.get(t)||0)+1)}let bit=0;for(const [t,c] of counts)if(c%2)bit^=f(t);if(counts.size<8||counts.has(r-1))check(bit===0,"involution block");involutions++}
 }
 for(const [p,r,pairs,n,e,expected] of cases){const qs=pairs.map(a=>a[0]),as=pairs.map(a=>a[1]);check(qs.reduce((v,q,i)=>v*q**(2*as[i]),1)===n,"degree");const k=Math.floor(Math.log2(n));check(6*2**k<=4*n&&4*n<7*2**k,"quarter");check(2*p**e<=n&&n<3*p**e,"band");const a=model(p,r,qs,as);check(a.total===expected,"actual sign");if(n===51854401)check(a.bits.filter(x=>x).length===4&&a.blocks.every(x=>x===0),"pure cancel");actual++;emit(JSON.stringify({n,p,e,blocks:a.blocks,xs:a.xs,total:a.total}))}
 emit(`PASS: ${comparisons} exponent-block comparisons; ${involutions} involution triples; ${actual} exact band/quarter certificates.`);
})(console.log);
