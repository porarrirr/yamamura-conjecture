// Exact bounded replay; all Number modular products are < 10^9.
function main(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const mod=(x,p)=>((x%p)+p)%p;
 const pow=(a,b,p)=>{let r=1;while(b>0n){if(b&1n)r=r*a%p;a=a*a%p;b>>=1n;}return r};
 const inv=(a,p)=>pow(mod(a,p),BigInt(p-2),p);
 const prime=n=>n>=2&&Array.from({length:Math.max(0,Math.floor(Math.sqrt(n))-1)},(_,i)=>i+2).every(i=>n%i);
 const ps=Array.from({length:10000},(_,i)=>i+2).filter(prime);
 const ds=ps.filter(d=>d>=3&&d<=31);
 const C=d=>(2n**BigInt(d*d)+1n)/3n;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 for(let i=0;i<ds.length;i++){assert(C(ds[i])%8n===3n,"nonsquare");for(let j=0;j<i;j++)assert(gcd(C(ds[i]),C(ds[j]))===1n,"coprime")}
 const residue=(n,p)=>mod((pow(2,n,p)+1)*inv(3,p),p);
 const sign=(a,p)=>a===0?0:pow(a,BigInt((p-1)/2),p)===1?1:-1;
 function trim(f){while(f.length&&f[f.length-1]===0)f.pop();return f}
 function rem(f,g,p){let r=f.slice(),b=inv(g[g.length-1],p);while(r.length>=g.length){const k=r.length-g.length,c=r[r.length-1]*b%p;for(let j=0;j<g.length;j++)if(g[j])r[k+j]=mod(r[k+j]-c*g[j],p);trim(r)}return r}
 function resultant(f,g,p){let c=1;while(g.length>1){let m=f.length-1,n=g.length-1,r=rem(f,g,p);if(!r.length)return 0;c=c*pow(g[n],BigInt(m-r.length+1),p)%p;if(m*n%2)c=mod(-c,p);f=g;g=r}return g.length?c*pow(g[0],BigInt(f.length-1),p)%p:0}
 function direct(n,p,Q){let A=Array(n+1).fill(0);for(let i=1;i<=n;i++){let j=i,v=1;while(j%p===0){j/=p;v*=p}if(v===Q)A[i]=inv(j,p)}return resultant(Array(n).fill(1),trim(A),p)}
 function verify(n,p,Q){const z=direct(n,p,Q),t=pow(inv(2,p),BigInt(n-1),p)*residue(BigInt(n),p)%p;assert(z===t,`full resultant n=${n}, p=${p}: ${z} != ${t}`)}
 let full=0,ramified=0,singular=0;
 for(const p of ps.filter(p=>p>=5&&p<=73))for(let n=5;n<=149;n+=4){let Q=p;while(Q*p<=n)Q*=p;if(2*Q<=n&&n<3*Q){verify(n,p,Q);full++;if(n%p===0)ramified++;if(residue(BigInt(n),p)===0)singular++}}
 let shifts=0,negative=0,zero=0,eligible=0,none=0;
 for(const p of ps.filter(p=>p>=5)){
   let hits=0;
   for(const d of ds){
     let z=residue(BigInt(d*d),p);assert(z===Number(C(d)%BigInt(p)),"integer comparison");
     if(sign(z,p)===-1)hits++;
     for(const k of [1,2,3,8]){
       const q=BigInt(p)**BigInt(2*k),s=(3n*q+BigInt(2*d-3))/2n,n=s*s;
       if(n<2n*q*q||n>=3n*q*q)continue;
       assert(s%2n===1n&&s%BigInt(p-1)===BigInt(d%(p-1)),"shift");
       assert(residue(n,p)===z,"squareclass");
       shifts++;if(sign(z,p)===-1)negative++;if(z===0)zero++;
     }
   }
   eligible++;if(!hits)none++;
 }
 for(const p of [5,7])for(const d of [3,5]){
   const q=p*p,s=(3*q+2*d-3)/2,n=s*s;
   assert(n>=2*q*q&&n<3*q*q,"actual band");verify(n,p,q*q);full++;
   if(n%p===0)ramified++;if(residue(BigInt(n),p)===0)singular++;
 }
 for(const p of [5,17])for(let s=1;s<2*(p-1);s+=2)assert(residue(BigInt(s*s),p)===1,"negative control");
 const out={independentClasses:ds.length,pairwiseGcd:ds.length*(ds.length-1)/2,fullResultants:full,ramified,singular,shifts,negative,zero,eligiblePrimes:eligible,noWitnessInFiniteShiftSet:none};
 return out;
}
console.log(JSON.stringify(main(),null,2));
