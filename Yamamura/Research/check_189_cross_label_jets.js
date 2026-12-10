'use strict';
const assert=(x,s)=>{if(!x)throw Error(s);};
const mod=(x,p)=>(x%p+p)%p;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const bigGcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const power=(a,e,p)=>{let z=1;for(;e;e=Math.floor(e/2)){if(e%2)z=z*a%p;a=a*a%p;}return z;};
const factors=n=>{const z=[];for(let q=2;q*q<=n;q++)if(n%q===0){z.push(q);while(n%q===0)n/=q;}return n>1?[...z,n]:z;};
const divisors=n=>{const q=[];for(let d=1;d*d<=n;d++)if(n%d===0){q.push(d);if(d*d!==n)q.push(n/d);}return q.sort((a,b)=>a-b);};
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const pgcd=(a,b,p)=>{a=trim(a.slice());b=trim(b.slice());while(b.length){
 const q=power(b.at(-1),p-2,p);
 for(let j=a.length-b.length;j>=0;j--){const c=a[j+b.length-1]*q%p;if(c)for(let k=0;k<b.length;k++)a[j+k]=mod(a[j+k]-c*b[k],p);}
 [a,b]=[b,trim(a)];
 }const q=power(a.at(-1),p-2,p);return a.map(c=>c*q%p);};
const invTable=(p,n)=>{const I=new Uint32Array(n+1);I[1]=1;for(let i=2;i<=n;i++)I[i]=p-(Math.floor(p/i)*I[p%i])%p;return I;};
const poly=(I,n,f,r,d,p)=>{const b=Array(d).fill(0);if(r===0)b[0]=1;for(let k=r||f,j=r?0:1;k<=n;k+=f,j++){const i=j%d;b[i]+=I[k];if(b[i]>=p)b[i]-=p;}return b;};
const phi=[];
for(const d of [63,189]){
 phi[d]=Array((d/7)*4+1).fill(0);
 [1,-1,0,1,-1,0,1,0,-1,1,0,-1,1].forEach((v,i)=>phi[d][d/21*i]=v);
}
const target=(n,p)=>{
 const ell=Number(bigGcd(189n,BigInt(p)**3n-1n)),f=189/ell;
 assert(f===1||f===3,'189 residual degree over F_(p^3)');
 // First block f*B0, using 1/(fj)=1/f*1/j.
 const I0=invTable(p,n/f),b=poly(I0,n/f,1,0,ell,p);b[0]=mod(b[0]+f-1,p);
 let g=pgcd(b,phi[ell].map(v=>mod(v,p)),p),r=0;
 if(g.length>1&&f>1){
   const I=invTable(p,n);
   for(r=1;r<f&&g.length>1;r++)g=pgcd(g,poly(I,n,f,r,ell,p),p);
 }
 return [f,g];
};
const sieve=B=>{const a=new Uint8Array(B+1);a.fill(1,2);for(let p=2;p*p<=B;p++)if(a[p])for(let v=p*p;v<=B;v+=p)a[v]=0;return a;};
const scan=(n,hi,cond=()=>true,sv=sieve(hi))=>{
 const count=[0,0],hits=[];
 for(let p=n+1;p<=hi;p++)if(sv[p]&&[1,4,16].includes(p%63)&&cond(p)){
  const [f,g]=target(n,p);
  count[f===1?0:1]++;
  if(g.length>1)hits.push([p,f,g]);
 }
 return {n,hi,count,hits};
};

const divmonic=(a,b,p)=>{
 const v=a.slice(), q=Array(Math.max(0,a.length-b.length+1)).fill(0);
 assert(b.at(-1)===1,'monic divisor');
 for(let j=v.length-b.length;j>=0;j--){
  const t=v[j+b.length-1];q[j]=t;
  for(let i=0;i<b.length;i++)v[i+j]=mod(v[i+j]-t*b[i],p);
 }
 assert(v.every(z=>!z),'exact quotient');return trim(q);
};
const xm1=(d,p)=>{const b=Array(d+1).fill(0);b[d]=1;b[0]=p-1;return b;};
const Tpoly=(I,n,f,p)=>{
 const m=n/f,a=Array(m+1);a[0]=f%2?1:p-1;
 let fac=1;for(let j=1;j<f;j++)fac=fac*j%p;
 for(let j=0;j<m;j++){
   let t=fac;for(let r=1;r<=f;r++)t=t*I[f*j+r]%p;
   a[j+1]=t;
 }
 return a;
};
const masks=(n,p,k,skip=true)=>{
 assert(factors(n).every(q=>(BigInt(p)**BigInt(k)-1n)%BigInt(q)===0n),'rad(n) splitting prerequisite');
 const L=Number(bigGcd(BigInt(n),BigInt(p)**BigInt(k)-1n)),I=invTable(p,n),out=[],pruned=[];
 for(const f of divisors(n/L)){
  const m=n/f;
  if(f>1&&f+1>m){pruned.push(f);if(skip)continue;}
  let base=xm1(L,p); base=divmonic(base,[p-1,1],p);
  const B0=poly(I,n,f,0,L,p);
  let direct=pgcd(base,B0,p),g=direct.slice();
  for(let r=1;r<f&&direct.length>1;r++)direct=pgcd(direct,poly(I,n,f,r,L,p),p);
  if(f>1&&g.length>1){
    let C=Tpoly(I,n,f,p);
    for(let j=0;j<=f&&g.length>1;j++){g=pgcd(g,C,p);C=C.slice(1).map((x,i)=>(i+1)*x%p);}
  }
  assert(g.join(',')===direct.join(','),'single compressed collision polynomial');
  if(f>1)for(const q of factors(f)){const omit=pgcd(g,xm1(L/q,p),p);g=divmonic(g,omit,p);}
  out.push([f,g]);
 }
 return {L,out,pruned};
};
const powerBig=(a,e,p)=>{let z=1n;for(;e;e>>=1n){if(e&1n)z=z*a%p;a=a*a%p;}return z;};
const invBig=(a,p)=>{let b=p,x=1n,y=0n;while(b){const k=a/b;[a,b]=[b,a-k*b];[x,y]=[y,x-k*y];}assert(a===1n,'unit');return (x%p+p)%p;};
const depth1=(n,p,u)=>{
 const P=BigInt(p),M=P*P,z=powerBig(BigInt(u),P,M);
 assert(powerBig(z,BigInt(n),M)===1n,'Teichmuller lift');
 let a=1n,v=1n;
 for(let j=1;j<=n;j++){v=v*z%M;a=(a+v*invBig(BigInt(j),M))%M;}
 assert(a%P===0n&&a!==0n,'exact depth 1');return Number(a/P);
};
const finds=(n,p)=>{
 const {L,out,pruned}=masks(n,p,1,false);
 const rows=[];
 for(const [f,g] of out)if(g.length>1){
  assert(f===1&&g.length===2,'single split station');
  const x=mod(-g[0],p),z=depth1(n,p,x);
  assert(power(x,189,p)===1&&power(x,63,p)!==1&&power(x,27,p)!==1,'exact order 189');
  rows.push([f,x,z]);
 }
 return {n,p,L,rows,pruned};
};

const jmod=(a,p)=>(a%p+p)%p;
const vprec=(x,p,s)=>{if(x===0n)return s;let i=0;while(x%p===0n){x/=p;i++;}return i;};
const choose=(n,k)=>{let t=1n;for(let i=1;i<=k;i++)t=t*BigInt(n-i+1)/BigInt(i);return t;};
const determinant=(A,p)=>{
 A=A.map(a=>a.slice());let det=1n;
 for(let i=0;i<A.length;i++){
  let j=i;while(j<A.length&&A[j][i]===0n)j++;
  if(j===A.length)return 0n;
  if(j!==i){[A[i],A[j]]=[A[j],A[i]];det=-det;}
  det=det*A[i][i]%p;const d=invBig(A[i][i],p);
  for(let k=i+1;k<A.length;k++){const m=A[k][i]*d%p;for(let l=i;l<A.length;l++)A[k][l]=jmod(A[k][l]-m*A[i][l],p);}
 }return jmod(det,p);
};
const jets=(n,J,p,x,expected)=>{
 const P=BigInt(p),s=3,M=P**3n,Q=BigInt(J),m=n/J;
 assert(power(x,m,p)===1&&x!==1,'nonidentity base root');
 const y=powerBig(BigInt(x),P**2n,M),u=invBig(y,M),base=y%P;
 const rs=Array(J).fill(0n),T=[J%2?1n:-1n];
 let yy=1n,fac=1n;for(let r=1;r<J;r++)fac=fac*BigInt(r)%M;
 for(let j=0;j<m;j++){
  let c=fac;
  for(let r=1;r<=J;r++){const z=invBig(BigInt(j*J+r),M);c=c*z%M;rs[r-1]=(rs[r-1]+yy*z)%M;}
  T.push(c);yy=yy*y%M;
 }
 rs[J-1]=(rs[J-1]+u)%M;
 const w=Array.from({length:J},(_,i)=>choose(J-1,i)*(i%2?-1n:1n));
 const E=[];for(let k=0;k<J;k++){
  let z=0n,v=u;
  for(let i=0;i<T.length;i++){const A=powerBig(jmod(Q*BigInt(i-1),M),BigInt(k),M);z=jmod(z+T[i]*v*A,M);v=v*y%M;}
  E.push(z);
 }
 const A=E.map((z,k)=>w.map((t,i)=>jmod(t*powerBig(M-BigInt(i+1),BigInt(k),M),M)).concat(z));
 for(let i=0;i<J;i++){
  let j=i;while(j<J&&A[j][i]%P===0n)j++;assert(j<J,'unit pivot');[A[i],A[j]]=[A[j],A[i]];
  const c=invBig(A[i][i],M);A[i]=A[i].map(t=>t*c%M);
  for(let j=0;j<J;j++)if(i!==j){const d=A[j][i];A[j]=A[j].map((v,l)=>jmod(v-d*A[i][l],M));}
 }
 const recovered=A.map(r=>r[J]);
 assert(recovered.join(',')===rs.join(','),'exact inverse jet transform modulo p^3');
 const t=Math.min(...E.map(z=>vprec(z,P,s)));
 assert(t===Math.min(...recovered.map(z=>vprec(z,P,s)))&&t<s,'exact depth');
 const z=recovered.map(a=>a/P**BigInt(t)%P);
 const b=[z[J-1]*base%P,...z.slice(0,J-1)];
 const mat=Array.from({length:J},()=>Array(J).fill(0n));
 for(let i=0;i<J;i++)for(let j=0;j<J;j++)mat[(i+j)%J][j]=b[i]*(i+j>=J?base:1n)%P;
 const norm=determinant(mat,P);
 assert(norm!==0n||expected===undefined,'nonzero leading norm');
 if(expected!==undefined)assert(t===expected[0]&&norm===BigInt(expected[1]),'exact depth and angular unit');
 return [t,String(norm)];
};
let rowcount=0;
for(const [n,p,k] of [[25,31,1],[49,71,1],[81,1039,1],[189,379,1],[441,457,3],[1701,69931,1]]){
 const q=masks(n,p,k,false);rowcount+=q.out.length;
}
const c1=finds(189,379),c2=finds(1701,69931);
assert(c1.rows.join(';')==='1,304,285'&&c2.rows.join(';')==='1,6556,51329','exact complete marked and external masks');
const control = [[189,1,379,304,[1,285]],[1701,1,69931,6556,[1,51329]]];
for(const [n,J,p,u,w] of control)jets(n,J,p,u,w);
const multi=[
 [25,5,31,5], [49,7,71,7], [81,9,1039,3], [189,3,379,63], [189,9,379,21],
 [1701,3,69931,63], [1701,9,69931,21]
];
for(const [n,J,p,d] of multi){
 // Some rows use d as an available divisor, not necessarily the full base order.
 const L=gcd(gcd(n/J,p-1),d); assert(L>1,'chosen split base root');
 let x=2;while(x<p&&(power(x,L,p)!==1||factors(L).some(q=>power(x,L/q,p)===1)))x++;
 assert(x<p,'primitive L');jets(n,J,p,x); 
}
assert(rowcount>=10,'coverage');

const beta=(p,x)=>{
 const js=[1,2,4,8,16,31,32,47,55,59,61,62];
 const eta=js.reduce((s,j)=>(s+power(x,3*j,p))%p,0);
 const prev=mod((14+eta-eta*eta)*power(2,p-2,p),p);
 return mod((1+eta)*power(1+prev,p-2,p),p);
};
assert(beta(69931,6556)===23410&&power(23410,34965,69931)===69930,'marked probe at 1701');
assert(6*1024<4*1701&&4*1701<7*1024,'strict Q3 n=1701');
const row=masks(14161,44269,1);
assert(row.L===119&&row.pruned.join(',')==='119'&&JSON.stringify(row.out)==='[[1,[34191,1]],[7,[1]],[17,[1]]]','known strict Q3 square witness');
assert(jets(14161,1,44269,10078,[1,40713]).join(',')==='1,40713','known depth');
const removed=divisors(1750329).filter(d=>{const f=d/gcd(d,63);return f*(f+1)>1750329;});
assert(removed.join(',')==='83349,194481,250047,583443,1750329','above-degree capacity cut');
console.log(JSON.stringify({rowcount, controls:[c1,c2],knownSquareDegree:14161,jetRows:control.length+multi.length+1,removed}));
if(typeof process!=="undefined"&&process.argv.includes("--scan")){
 const q=scan(1750329,1800000);
 assert(JSON.stringify(q.count)==='[103,198]'&&q.hits.length===0,'exact near-above scan');
 console.log(JSON.stringify(q));
}


const prep=(n,d)=>{
 assert(n%d===0,'complete progressions');
 const C=[];
 for(let r=1;r<=d;r++){
   const make=(a,b)=>{
    if(b-a===1)return [1n,BigInt(r+d*a)];
    const c=(a+b)>>1;
    const [l,u]=make(a,c),[m,v]=make(c,b);
    return [l*v+m*u,u*v];
   };
   C[r%d]=make(0,n/d);
 }
 return C;
};
const batched=(p,C,f,r)=>{
 const ell=C.length/f,P=BigInt(p),A=Array(ell).fill(0),D=[],pref=[1];
 for(let i=0;i<ell;i++){
  const ops=C[i*f+r]; const a=Number(ops[0]%P),b=Number(ops[1]%P);
  A[i]=a;D.push(b);pref.push(pref.at(-1)*b%p);
 }
 let w=power(pref.at(-1),p-2,p);
 for(let i=ell-1;i>=0;i--){A[i]=A[i]*(w*pref[i]%p)%p;w=w*D[i]%p;}
 if(r===0)A[0]=mod(A[0]+1,p);
 return A;
};
const fastScan=(n,lo,hi)=>{
 const C=prep(n,189),sv=sieve(hi),counts=[0,0],hits=[];
 for(let p=lo;p<=hi;p++)if(sv[p]&&[1,4,16].includes(p%63)){
  const ell=Number(bigGcd(189n,BigInt(p)**3n-1n)),f=189/ell;
  counts[f===1?0:1]++;
  let g=phi[ell].map(x=>mod(x,p));for(let r=0;r<f&&g.length>1;r++)g=pgcd(g,batched(p,C,f,r),p);
  if(g.length>1)hits.push([p,f,g]);
 }
 return {n,lo,hi,counts,hits};
};
const prtree=ps=>{
 let layer=ps.map(BigInt), out=[layer];
 while(layer.length>1){const down=[];for(let i=0;i<layer.length;i+=2)down.push(layer[i]*(layer[i+1]??1n));out.push(down);layer=down;}
 return out;
};
const remainderList=(n,tree)=>{
 let row=[n%tree.at(-1)[0]];
 for(let i=tree.length-2;i>=0;i--){
  const lev=tree[i],next=Array(lev.length);
  for(let j=0;j<lev.length;j++)next[j]=row[j>>1]%lev[j];
  row=next;
 }
 return Uint32Array.from(row,Number);
};
const wide=(n,lo,hi)=>{
 const sv=sieve(hi),pack=[[],[]];
 for(let p=lo;p<=hi;p++)if(sv[p]&&[1,4,16].includes(p%63))
  pack[p%63===1?0:1].push(p);
 const C=prep(n,189),hits=[];
 for(let k=0;k<2;k++){
  const ps=pack[k];if(!ps.length)continue;
  const f=k?3:1,L=189/f,tree=prtree(ps);
  const F=Array.from({length:L},(_,j)=>C[f*j].map(u=>remainderList(u,tree)));
  for(let i=0;i<ps.length;i++){
   const p=ps[i],pref=[1],A=Array(L);
   for(let j=0;j<L;j++)pref.push(pref.at(-1)*F[j][1][i]%p);
   let w=power(pref.at(-1),p-2,p);
   for(let j=L-1;j>=0;j--){const d=F[j][1][i];A[j]=F[j][0][i]*(w*pref[j]%p)%p;w=w*d%p;}
   A[0]=mod(A[0]+1,p);
   let g=pgcd(A,phi[L].map(x=>mod(x,p)),p);
   for(let r=1;r<f&&g.length>1;r++)g=pgcd(g,batched(p,C,f,r),p);
   if(g.length>1)hits.push([p,f,g]);
  }
 }
 return {n,lo,hi,counts:pack.map(x=>x.length),hits:hits.sort((a,b)=>a[0]-b[0])};
};
if(typeof process!=="undefined"&&process.argv.includes("--wide")){
 const q=wide(1750329,1750330,5000000);
 assert(JSON.stringify(q.counts)==='[5958,12028]'&&q.hits.length===0,'exact fast above-degree scan');
 console.log(JSON.stringify(q));
}
