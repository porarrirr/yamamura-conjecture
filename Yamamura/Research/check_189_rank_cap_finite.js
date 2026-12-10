'use strict';
// Independent finite rank, sign, and actual H_68 controls.
const check=(x,s)=>{if(!x)throw Error(s);};
const abs=x=>x<0n?-x:x;
const md=(x,m)=>(x%m+m)%m;
const gcd0=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const primes=n=>{const S=new Uint8Array(n+1);S.fill(1,2);for(let p=2;p*p<=n;p++)if(S[p])for(let j=p*p;j<=n;j+=p)S[j]=0;return Array.from(S,(s,i)=>s?i:0).filter(Boolean);};
const bipow=(m,x,e)=>{let r=1n;while(e){if(e&1n)r=r*x%m;x=x*x%m;e>>=1n;}return r;};
const bareiss=A=>{
 const a=A.map(v=>v.slice());let z=1n,sign=1n,d=a.length;
 for(let i=0;i<d-1;i++){
  let k=i;while(k<d&&!a[k][i])k++;if(k===d)return 0n;
  if(k!==i){[a[i],a[k]]=[a[k],a[i]];sign=-sign;}
  const c=a[i][i];
  for(let k=i+1;k<d;k++)for(let j=i+1;j<d;j++){
   const b=c*a[k][j]-a[k][i]*a[i][j];
   check(b%z===0n,'Bareiss exact pivot');a[k][j]=b/z;
  }
  for(let k=i+1;k<d;k++)a[k][i]=0n;
  z=c;
 }
 return sign*a[d-1][d-1];
};
const gcdHalf=(x,y)=>gcd0(abs(x),abs(y));
const roughFast=(x,D)=>{let g=1n;while(x>1n&&(g=gcdHalf(x,D))>1n)x/=g;return [x];};
const rankForms=([a,b,c])=>[(a+21n*c)**2n-b*(21n*b+28n*c),28n*c*c-a*b,b*b-c*(a+21n*c)];
const newCap=abc=>{
 const g=abc.map(abs).reduce(gcdHalf);
 if(!g)return {cap:0n,g};
 const [a,b,c]=abc.map(x=>x/g),[,B,C]=rankForms([a,b,c]),h=gcdHalf(abs(B),abs(C));
 // h=0 iff the primitive element is a rational unit direction: b=c=0.
 if(!h){check(b===0n&&c===0n,"rank forms zero");return {cap:g,g};}
 const [unramifiedCandidate]=roughFast(h,gcdHalf(abs(b),abs(c)));
 return {cap:g*unramifiedCandidate,g};
};
const comps=([a,b,c])=>{
 const mat=[[a,28n*c,28n*b],[b,a+21n*c,21n*b+28n*c],[c,b,a+21n*c]];
 const Q=rankForms([a,b,c]),P=bareiss(mat),e2=Q[0]+2n*a*(a+21n*c)-56n*b*c;
 return {P,e2};
};

const finite=()=>{
 const primeList=primes(600).filter(p=>p>3&&p!==7);
 let cases=0,marked=0;
 for(const p0 of primeList){
  const p=BigInt(p0),roots=Array.from({length:p0},(_,i)=>BigInt(i)).filter(x=>md(x**3n-21n*x-28n,p)===0n);
  check(roots.length===0||roots.length===3,"cyclic cubic");
  const leg=x=>{const y=bipow(p,md(x,p),(p-1n)/2n);return y===p-1n?-1n:y;};
  for(const z of [...Array.from({length:80},(_,i)=>[i*i+11,13*i+5,i*i*i-12].map(BigInt)),[0n,0n,0n],[1n,0n,0n],[0n,1n,0n], ...roots.flatMap(r=>[0n,1n,2n].map(k=>[r*r-21n+k*p,r,p+1n]))]){
   const [a,b,c]=z,{P,e2}=comps(z),rank=rankForms(z).every(x=>x%p===0n);
   const zero=roots.filter(r=>md(a+b*r+c*r*r,p)===0n),all=z.every(x=>x%p===0n);
   check(rank===(roots.length?zero.length>=2:all),"rank vs three labels");
   check(rank===(P%p===0n&&e2%p===0n),"rank vs norm/e2");
   const h=newCap(z).cap;
   const [q0,q1,q2]=rankForms(z),q12=gcdHalf(q1,q2);
   check(rank===(gcdHalf(q0,q12)%p===0n),"adjugate first-column criterion");
   check(rank===(h%p===0n),"two quadratics + content");
   if(roots.length===3&&zero.length===2){
    const r=roots.find(r=>!zero.includes(r)),beta=x=>md((1n+x)*bipow(p,md((16n+x-x*x)*(p+1n)/2n,p),p-2n),p);
    check(c%p!==0n&&md(c*r-b,p)===0n,"remaining root");
    check(leg(beta(zero[0]))*leg(beta(zero[1]))===leg(-2n*c*(b+3n*c)),"marked pair");
    check(leg(beta(r))===leg(-2n*(r+3n)),"simplified beta");
    marked++;
   }
   cases++;
  }
 }
 console.log({cases,marked});
};
const marked379=()=>{
 const p=379n,primitive=2n;check(bipow(p,primitive,189n)===378n,"primitive base sign");
 const z=bipow(p,primitive,2n);for(const ell of [3n,7n])check(bipow(p,z,189n/ell)!==1n,"order 189");
 const J=[1,2,4,8,16,31,32,47,55,59,61,62];
 const values=new Map(),zeros=[];
 for(let j=1;j<189;j++)if(gcd0(BigInt(j),189n)===1n){
   const x=bipow(p,z,BigInt(j)),eta=J.reduce((s,k)=>md(s+bipow(p,x,BigInt(3*k)),p),0n);
   let v=0n;for(let k=1n;k<=68n;k++)v=md(v+bipow(p,x,k)*bipow(p,k,p-2n),p);
   values.set(eta,(values.get(eta)??1n)*v%p);if(!v)zeros.push([x,eta]);
 }
 check(values.size===3&&zeros.length===2&&zeros.some(z=>z[0]===369n&&z[1]===281n)&&zeros.some(z=>z[0]===301n&&z[1]===83n),"actual harmonic marked roots");
 const [r,v]=[...values].find(x=>x[1]);const c=md(v*bipow(p,md(3n*r*r-21n,p),p-2n),p);
 const b=md(c*r,p),a=md(c*(r*r-21n),p);
 check([...values].every(([x,v])=>md(a+b*x+c*x*x,p)===v),"rank-one interpolation");
 check(rankForms([a,b,c]).every(q=>q%p===0n)&&bipow(p,md(-2n*c*(b+3n*c),p),189n)===378n,"actual rank-one mark");
 console.log({p:379,r:String(r),v:String(v),abc:[a,b,c].map(String),marks:zeros.map(z=>z.map(String))});
};
finite();marked379();

const jet379=()=>{
 const p=379n,M=p*p,gen=bipow(p,2n,2n);
 const J=[1,2,4,8,16,31,32,47,55,59,61,62];
 const inv=(x,m)=>{let a=md(x,m),b=m,u=1n,v=0n;while(b){const q=a/b;[a,b]=[b,a%b];[u,v]=[v,u-q*v];}check(a===1n,"unit");return md(u,m);};
 const roots=[...Array(188)].map((_,k)=>k+1).filter(j=>j%3&&j%7)
  .map(j=>{const x=bipow(M,bipow(p,gen,BigInt(j)),p);
   const eta=J.reduce((s,k)=>md(s+bipow(M,x,BigInt(3*k)),M),0n);return {x,eta};});
 for(const b0 of [121n,2n]){
  const n=3n**40n*7n**(2n*b0);let pe=1n;while(pe*p<=n)pe*=p;
  const top=n/pe,second=n/(pe/p);check(top===68n,"active band");
  const A=Array(189).fill(0n);
  for(let j=1n;j<=top;j++)A[Number(j%189n)]=md(A[Number(j%189n)]+inv(j,M),M);
  for(let j=1n;j<=second;j++)if(j%p)A[Number(j%189n)]=md(A[Number(j%189n)]+p*inv(j,p),M);
  const norm=new Map();
  for(const {x,eta} of roots){
   let v=0n;for(let i=188;i>=0;i--)v=md(v*x+A[i],M);
   norm.set(eta,md((norm.get(eta)??1n)*v,M));
  }
  check(norm.size===3,"three actual label lifts");
  // Independent Lagrange interpolation of relative products.
  const R=[...norm],v=[0n,0n,0n];
  for(let i=0;i<3;i++){
   const [x,u]=R[i],y=R[(i+1)%3][0],z=R[(i+2)%3][0],d=u*inv((x-y)*(x-z),M)%M;
   for(const [j,t] of [y*z,-y-z,1n].entries())v[j]=md(v[j]+t*d,M);
  }
  const [a,b,c]=v,r=md(b*inv(c,M),M),q=md(a*inv(c,M)-r*r+21n,M),delta=md(r**3n-21n*r-28n,M);
  const keep=R.filter(([,v])=>v%p!==0n),drop=R.filter(([,v])=>v%p===0n);
  check(keep.length===1&&drop.length===2&&md(keep[0][0]-r,p)===0n&&q%p===0n&&delta%p===0n,"rank-one lifts");
  const Q=q/p,T=delta/p;
  for(const [x,y] of drop)
    check(y!==0n&&y/p===md(c*(Q-T*inv(x-r,p)),p),"individual exact first digit");
  const D=md(3n*r*r-21n,p),W=md(Q*Q*D+3n*r*Q*T+T*T,p)*inv(D,p)%p;
  const Wdirect=md((drop[0][1]/p)*(drop[1][1]/p)*inv(c*c,p),p);
  check(W!==0n&&W===Wdirect,"relative pair unit via quadratic jets");
  console.log({b:String(b0),a:40,prime:379,missing:String(r%p),
    q1:String(Q),delta1:String(T),unitOverCSquare:String(W),sign:bipow(p,W,189n)===1n?1:-1});
 }
};

jet379();

const jetStress=()=>{
 let cases=0,deeper=0,square=0,nonsquare=0;
 const vP=(x,p,h)=>{let i=0;while(i<h&&x%p===0n){x/=p;i++;}return i;};
 const eq=x=>x**3n-21n*x-28n;
 for(const p0 of primes(600)){
  if(p0<=3||p0===7)continue;
  const p=BigInt(p0),m=p**5n,roots=Array.from({length:p0},(_,i)=>BigInt(i)).filter(x=>eq(x)%p===0n);
  if(roots.length!==3)continue;
  const lifts=roots.map(x=>{for(let D=p;D<m;D*=p){
   const a=md((eq(x)/D)*bipow(p,md(3n*x*x-21n,p),p-2n),p);x=md(x-D*a,D*p);
  }check(eq(x)%m===0n,"lift");return x;});
  for(let i=0;i<3;i++)for(let k=1;k<=3;k++)for(let mode=0;mode<5;mode++){
   const P=p**BigInt(k),X=lifts[(i+1)%3],Y=lifts[(i+2)%3];
   const r=md(lifts[i]+(mode===0?p*P:P),m),T=md(eq(r),m);
   const div=(x)=>bipow(m,md(x,m),p**4n*(p-1n)-1n);
   // Different heights, equal height, and exactly one extra cancellation.
   const q=mode===0?P:mode===1?p*P:mode===2?P:
      md(T*div((mode===3?X:Y)-r)+p*P,m);
   const [u,v]=[X,Y].map(x=>md(x*x+r*x+r*r-21n+q,m));
   const Ku=vP(u,p,5),Kv=vP(v,p,5),K=Math.min(vP(q,p,5),vP(T,p,5));
   check(K===k&&Math.min(Ku,Kv)===K,"exact minimum over p^5");
   check(mode<3|| (mode===3?Ku>K&&Kv===K:Kv>K&&Ku===K),"one deeper root");
   const Q=q/P%p,D=T/P%p,d=md(3n*r*r-21n,p);
   const out=md(Q*Q+(3n*r*Q*D+D*D)*bipow(p,d,p-2n),p);
   check(out===u/P*(v/P)%p,"two-jet product at minimum depth");
   if(!out)deeper++;
   else if(bipow(p,out,(p-1n)/2n)===1n)square++;
   else nonsquare++;

   if(Ku<5&&Kv<5){
    const chi=x=>bipow(p,md(-2n*(x+3n),p),(p-1n)/2n)===1n?1:-1;
    const sign=(Ku%2?chi(X):1)*(Kv%2?chi(Y):1);
    const paired=(K%2?chi(r):1);
    const rest=(Math.abs(Ku-Kv)%2?(Ku>Kv?chi(X):chi(Y)):1);
    check(chi(X)*chi(Y)===chi(r)&&sign===paired*rest,"paired Jacobi parity removal");
   }
   cases++;
  }
 }
 console.log({depthStress:cases,deeper,square,nonsquare});
};
jetStress();

const jacobi=(v,m)=>{
 let a=md(v,m),n=m,s=1;
 while(a){
  while(a%2n===0n){a/=2n;if([3n,5n].includes(n%8n))s=-s;}
  if(a%4n===3n&&n%4n===3n)s=-s;
  [a,n]=[n%a,a];
 }
 return n===1n?s:0;
};
const compositeMarks=()=>{
 let a=1n,b=0n,c=1n,M=1n,H=1n,expected=1;
 const ps=[379n,757n,1009n];
 const exp=[1n,2n,3n];
 for(let i=0;i<ps.length;i++){
  const p=ps[i],k=exp[i],m=p**(k+1n),
    roots=Array.from({length:Number(p)},(_,j)=>BigInt(j)).filter(x=>(x**3n-21n*x-28n)%p===0n);
  check(roots.length===3,"split CRT control");
  let r=i===0?roots.find(x=>bipow(p,md(-2n*(x+3n),p),(p-1n)/2n)===p-1n):roots.find(x=>bipow(p,md(-2n*(x+3n),p),(p-1n)/2n)===1n);
  for(let p0=p;p0<m;p0*=p)
    r=md(r-p0*md(((r**3n-21n*r-28n)/p0)*bipow(p,md(3n*r*r-21n,p),p-2n),p),p0*p);
  const x=md(r*r-21n+p**k,m),am=bipow(m,M,p**k*(p-1n)-1n);
  a+=M*md((x-a)*am,m);b+=M*md((r-b)*am,m);M*=m;
  H*=p**k;
  if(k%2n)expected*=bipow(p,md(-2n*(r+3n),p),(p-1n)/2n)===1n?1:-1;
 }
 const [,B,C]=rankForms([a,b,c]),m=gcdHalf(M,gcdHalf(B,C));
 check(m===H&&gcdHalf(a,gcdHalf(c,m))===1n,"composite signed gcd support");
 check(expected===-1&&jacobi(-2n*c*(b+3n*c),H)===expected,"composite factorization-free mark");
 console.log({jacobiModulus:String(H),jacobi:expected});
};
compositeMarks();
