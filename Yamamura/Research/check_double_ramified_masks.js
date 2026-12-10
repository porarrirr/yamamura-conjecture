// Independent, residue-degree-capped check for the two above-degree sign cuts.

const ck=(b,s)=>{if(!b)throw Error(s)};
const mp=(a,e,p)=>{a=(a%p+p)%p;let r=1;for(e=BigInt(e);e;e>>=1n){if(e&1n)r=r*a%p;a=a*a%p}return r};
const leg=(a,p)=>mp(a,(p-1)/2,p)===p-1?-1:mp(a,(p-1)/2,p);
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a};
const div=(a,b,p)=>{let q=Array(Math.max(a.length-b.length+1,0)).fill(0);a=a.slice();const j=mp(b.at(-1),p-2,p);while(a.length>=b.length){let d=a.length-b.length,k=a.at(-1)*j%p;q[d]=k;for(let i=0;i<b.length;i++)a[d+i]=(a[d+i]+p-k*b[i]%p)%p;trim(a)}return [trim(q),a]};
const mul=(a,b,p)=>{if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return trim(c)};
const xpow=(n,h,p)=>{let x=div([0,1],h,p)[1],r=[1];while(n){if(n&1n)r=div(mul(r,x,p),h,p)[1];n>>=1n;if(n)x=div(mul(x,x,p),h,p)[1]}return r};

const gcd=(a,b,p)=>{while(b.length)[a,b]=[b,div(a,b,p)[1]];return a.map(x=>x*mp(a.at(-1),p-2,p)%p)};
const oddclasses=(n,q,r)=>{
 const N=r*r,hi=Math.floor(n/2),S=new Uint8Array(hi+1);for(let p=2;p*p<=hi;p++)if(!S[p])for(let k=p*p;k<=hi;k+=p)S[k]=1;
 let candidates=0;const hits=[];
 let odd=r-1;while(odd%2===0)odd/=2;
 for(let p=3;p<=hi;p+=2){
   if(S[p]||p===q||p===r||leg(p,q)!==-1||mp(p,odd,r)!==1)continue;
 candidates++;
 let P=p,e=1;while(P*p<=n){P*=p;e++}
 const m=Math.floor(n/P);
 if(m===2){if(p>3&&mp(p-2,N,p)===1)hits.push({p,e,m,h:[2,1]});continue;}
 if(m<=1)continue;
 let f=1,x=p%r;
 while(x!==1){x=x*(p%r)%r;f++;}
 if(m-1<f)continue;
 // For a root of exact order r^k, f=ord_r(p) divides its
 // residue degree d, and v_r(p^d-1)=v_r(p^f-1)+v_r(d/f).
 const K=(mp(p,f,N)===1||Math.floor((m-1)/f)>=r)?N:r;
 let iv=new Uint32Array(m+1);iv[1]=1;
 for(let i=2;i<=m;i++)iv[i]=p-Math.floor(p/i)*iv[p%i]%p;
 let H=Array(Math.min(m,K)).fill(0);
 for(let i=1;i<=m;i++)H[(i-1)%K]=(H[(i-1)%K]+iv[i])%p;
 trim(H);
 let g;
 if(K<=m){const t=Array(K+1).fill(0);t[0]=p-1;t[K]=1;g=gcd(t,H,p)}
 else {const t=xpow(BigInt(K),H,p);t[0]=((t[0]??0)+p-1)%p;g=gcd(trim(t),H,p)}
 if(g.reduce((a,b)=>(a+b)%p,0)===0){const [h,s]=div(g,[p-1,1],p);ck(!s.length,"exact identity");g=h}
 if(g.length>1)hits.push({p,e,m,h:g});
 }
 return {n,q,r,candidates,hits};
};
const n=process.argv[2]?Number(process.argv[2]):7295401,q=process.argv[3]?Number(process.argv[3]):37,r=process.argv[4]?Number(process.argv[4]):73;
ck(Number.isSafeInteger(n)&&n===q*q*r*r&&n<=28000000,"safe tested degree range");
for(const [a,b] of [[q,r],[r,q]]){
 const x=oddclasses(n,a,b);console.log(JSON.stringify(x));
 if(n===26429881)ck(a===53?x.candidates===13495&&!x.hits.length:x.candidates===107654&&x.hits.map(z=>z.p).join()==="107,6361,2782183,5952007","second independently capped mask census");
 if(n===25694761)ck(a===37?x.candidates===52455&&x.hits.map(z=>z.p).join()==="391273":x.candidates===105164&&x.hits.map(z=>z.p).join()==="149,5477","control independently capped mask census");
 if(n===7295401)ck(a===37?x.candidates===16376&&x.hits.map(z=>z.p).join()==="439,1753":x.candidates===32606&&x.hits.map(z=>z.p).join()==="17761,30119","complete independently capped mask census");
}
