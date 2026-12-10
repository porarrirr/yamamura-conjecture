"use strict";

function isPrime(n){if(n<2)return false;if(n%2===0)return n===2;for(let j=3;j*j<=n;j+=2)if(n%j===0)return false;return true;}
function fac(n){let F=[];for(let a=2;a*a<=n;++a)while(n%a===0){F.push(a);n/=a;}if(n>1)F.push(n);return F;}
function pow(a,e,p){let z=1;for(;e;e=Math.floor(e/2),a=a*a%p)if(e%2)z=z*a%p;return z;}
const mod=(x,p)=>(x%p+p)%p;
function hard(n){const A=2**Math.floor(Math.log2(n));return 6*A<=4*n&&4*n<7*A;}
const gam={
 31:[-1,-1,0],43:[-4,-3,-3],109:[-1,-1,0],127:[-3,-1,-2],157:[-15,-12,-11],
 223:[-3,-1,-2],229:[-3,-3,-2],
 151:[1,3,3,2,2],241:[4,3,3,3,3],251:[0,-2,-2,1,0],571:[0,-1,-2,1,0],641:[1,-2,-2,-3,2]
};

function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function buildRoot(p,N){let f=[...new Set(fac(N))];for(let a=2;;++a){let r=pow(a,(p-1)/N,p);if(f.every(l=>pow(r,N/l,p)!==1))return r;}}
function transform(data,N,p,R){
 const W=new Float64Array(N), rad=fac(N);W[0]=1;for(let i=1;i<N;++i)W[i]=W[i-1]*R%p;
 function rec(o,st,n,lev){
  if(n===1)return data[o];
  const r=rad[lev], q=n/r, a=new Float64Array(n), chunks=[];
  if(q===1){for(let j=0;j<r;++j)chunks.push(rec(o+j*st,st*r,q,lev+1));
   for(let k=0;k<n;++k){let z=0, u=0, step=k*st;for(let j=0;j<r;++j){z=(z+chunks[j]*W[u])%p;u+=step;if(u>=N)u-=N;}a[k]=z;}
  }else{
   for(let j=0;j<r;++j)chunks.push(rec(o+j*st,st*r,q,lev+1));
   for(let k=0;k<n;++k){let z=0,u=0,step=k*st,l=k%q;for(let j=0;j<r;++j){z=(z+chunks[j][l]*W[u])%p;u+=step;if(u>=N)u-=N;}a[k]=z;}
  }return a;
 }return rec(0,1,N,0);
}
function part(n,p,d){
 let a=n/d,inv=new Float64Array(n+1);inv[1]=1;
 for(let i=2;i<=n;++i)inv[i]=(p-Math.floor(p/i)*inv[p%i]%p)%p;
 const chunks=Array.from({length:a},()=>new Float64Array(d));
 for(let i=0;i<=n;++i){let k=i%a,j=Math.floor(i/a)%d;
 chunks[k][j]=(chunks[k][j]+(i===0?1:inv[i]))%p;}
 const R=buildRoot(p,d),D=chunks.map(x=>transform(x,d,p,R));
 let zero=[],other=1,unsplit=[],alpha=1;
 if(a===1){for(let k=1;k<d;++k){alpha=alpha*R%p;
   if(D[0][k]===0)zero.push({x:alpha,k,order:d/gcd(d,k)});else other=other*D[0][k]%p;
 }}else if(a===3){
  let z=1, j=0;
  for(let k=0;k<d;++k){const x=D[0][j],y=D[1][j]*z%p,w=D[2][j]*(z*z%p)%p;
   const f=(x+y+w)%p;
   if(k){if(f===0)zero.push({x:z,k,order:d/gcd(d,k)});else other=other*f%p;}
   j=(j+3)%d;z=z*R%p;
  }
  z=1;
  for(let j=0;j<d;++j){
   if(j%3){
    const a=D[0][j],b=D[1][j],c=D[2][j];
    const f=mod(a*a%p*a%p+(b*b%p*b%p)*z%p+(c*c%p*c%p)*(z*z%p)%p-3*((a*b%p)*c%p)*z%p,p);
    if(f===0)unsplit.push(j);else other=other*f%p;
   }z=z*R%p;
  }
 }
 return {R,zero,other,unsplit};
}
const pool=[];
for(let s=3;s<=1701;s+=2){
 let n=s*s;if(!hard(n))continue;
 const sf=[...new Set(fac(s))], use=sf.filter(q=>gam[q]&&sf.every(r=>r===3||r===q||pow(r%q,(q-1)/gam[q].length,q)!==1));
 if(!use.length)continue;
 for(const t of [1,3])if(n%t===0){const d=n/t;
 for(let a=2;a<=18;a+=2){const p=a*d+1;if(p<=n||n/gcd(p-1,n)!==t||p>=33554432||!isPrime(p))continue;
 pool.push({s,n,a,p,d,t,use,cost:n*fac(d).reduce((a,b)=>a+b,0)});
 }}
}
pool.sort((a,b)=>a.cost-b.cost);

function check(x,t){if(!x)throw Error(t??"check");}
function binv(a,m){let s=m,r=a,u=0n,v=1n;while(r){let q=s/r;[s,r]=[r,s-q*r];[u,v]=[v,u-q*v];}check(s===1n);return (u%m+m)%m;}
function unitAt(n,p,x){
 const P=BigInt(p),M=P*P;let z=0n;
 for(let j=n;j>=1;--j)z=(z*BigInt(x)+binv(BigInt(j),M))%M;
 z=(z*BigInt(x)+1n)%M;check(z%P===0n&&z!==0n);
 return Number(z/P);
}
const expected=[129298,168354];
function confirm(row,z){
 check(row.n===106929&&row.p===213859&&z.zero.length===2&&z.unsplit.length===0);
 check(z.zero.every((a,i)=>a.x===expected[i]&&a.order===35643));
 const angle=z.zero.map(a=>unitAt(row.n,row.p,a.x)),unit=angle.reduce((v,a)=>v*a%row.p,z.other);
 check(unit===174388&&pow(unit,(row.p-1)/2,row.p)===row.p-1);
 return {...row,...z,angle,unit};
}
if(typeof process!=="undefined"&&process.argv.includes("--reference")){
 const row=pool.find(x=>x.n===106929&&x.p===213859);
 console.log(JSON.stringify(confirm(row,part(row.n,row.p,row.d))));
}else{
const out=[];
for(const row of pool){
 const z=part(row.n,row.p,row.d);
 if(z.zero.length+z.unsplit.length>1)out.push(confirm(row,z));
}
check(pool.length===33&&out.length===1);
console.log(JSON.stringify({total:pool.length,multi:out}));
}
