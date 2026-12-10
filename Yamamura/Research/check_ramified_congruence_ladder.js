// Exact independent finite-field and integer determinant replay. Node.js, no dependencies.

const ck=(b,s)=>{if(!b)throw Error(s)};
const mp=(a,e,p)=>{a=(a%p+p)%p;let r=1;for(e=BigInt(e);e;e>>=1n){if(e&1n)r=r*a%p;a=a*a%p}return r};
const leg=(a,p)=>mp(a,(p-1)/2,p)===p-1?-1:mp(a,(p-1)/2,p);
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a};
const div=(a,b,p)=>{let q=Array(Math.max(a.length-b.length+1,0)).fill(0);a=a.slice();const j=mp(b.at(-1),p-2,p);while(a.length>=b.length){let d=a.length-b.length,k=a.at(-1)*j%p;q[d]=k;for(let i=0;i<b.length;i++)a[d+i]=(a[d+i]+p-k*b[i]%p)%p;trim(a)}return [trim(q),a]};
const mul=(a,b,p)=>{if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return trim(c)};
const xpow=(n,h,p)=>{let x=div([0,1],h,p)[1],r=[1];while(n){if(n&1n)r=div(mul(r,x,p),h,p)[1];n>>=1n;if(n)x=div(mul(x,x,p),h,p)[1]}return r};
const res=(A,B,p)=>{let r=1;for(;;){const a=A.length-1,b=B.length-1;if(b<0)return 0;if(b===0)return r*mp(B[0],a,p)%p;const R=div(A,B,p)[1],c=R.length-1;if(c<0)return 0;r=r*mp(B.at(-1),a-c,p)%p;if(a*b%2)r=(p-r)%p;A=B;B=R}};
const leads=(n,p)=>{let y=n,e=0;while(y>=p){y/=BigInt(p);e++}return [Number(y),e]};
const u=(N,m,p,restore=false)=>{if(m===1)return 1;const K=Array.from({length:m},(_,i)=>mp(i+1,p-2,p));const t=xpow(N,mul([p-1,1],K,p),p);t[0]=((t[0]??0)+p-1)%p;const [g,r]=div(trim(t),[p-1,1],p);ck(!r.length,"exact divide");const r0=res(K,g,p);return restore&&g.length?r0*mp(K.at(-1),N-BigInt(g.length),p)%p:r0};
const q3=n=>{let t=1n<<BigInt(n.toString(2).length-1);return 6n*t<4n*n&&4n*n<7n*t};
const Icheck=(v,s)=>{if(!v)throw Error(s);};
const Ig=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const Iabs=x=>x<0n?-x:x;
const Itrim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const Idiv=(a,b)=>{
 const r=a.slice(),q=Array(Math.max(0,a.length-b.length+1)).fill(0n);
 while(r.length>=b.length){
  const j=r.length-b.length,v=r.at(-1);q[j]=v;
  for(let k=0;k<b.length;k++)r[k+j]-=v*b[k];
  Itrim(r);
 }
 return [Itrim(q),r];
};
const Icache=new Map([[1,[-1n,1n]]]);
const Icyclo=d=>{
 if(Icache.has(d))return Icache.get(d);
 let p=Array(d+1).fill(0n);p[0]=-1n;p[d]=1n;
 for(let i=1;i<d;i++)if(d%i===0){const[q,r]=Idiv(p,Icyclo(i));Icheck(r.length===0,"cyclotomic exact quotient");p=q;}
 Icache.set(d,p);return p;
};
const Ibareiss=A=>{
 const d=A.length;let z=1n,s=1n;
 for(let i=0;i+1<d;i++){
  let j=i;while(j<d&&!A[j][i])j++;if(j===d)return 0n;
  if(j!==i){[A[j],A[i]]=[A[i],A[j]];s=-s;}
  for(let k=i+1;k<d;k++)for(let l=i+1;l<d;l++){
   const x=A[i][i]*A[k][l]-A[k][i]*A[i][l];Icheck(x%z===0n,"Bareiss exact");A[k][l]=x/z;
  }
  z=A[i][i];
 }
 return s*A[d-1][d-1];
};
const IDnorm=(n,d)=>{
 let D=1n;for(let k=1n;k<=BigInt(n);k++)D=D/Ig(D,k)*k;
 const H=Array(d).fill(0n);H[0]=D;for(let k=1;k<=n;k++)H[k%d]+=D/BigInt(k);
 const P=Icyclo(d),r=Idiv(Itrim(H),P)[1],k=P.length-1,A=Array.from({length:k},()=>Array(k).fill(0n));let u=r;
 for(let j=0;j<k;j++){for(let i=0;i<k;i++)A[i][j]=u[i]??0n;u=Idiv([0n,...u],P)[1];}
 return Ibareiss(A);
};


const H=(m,p)=>Array.from({length:m},(_,i)=>mp(i+1,p-2,p));
const fold=(N,K,p)=>{
 const d=K.length-1;
 const xi=a=>div([0,...a],K,p)[1];
 let g=[],term=[1];
 for(let j=0;j<N;j++){
  g=trim(Array.from({length:d},(_,i)=>((g[i]??0)+(term[i]??0))%p));
  term=xi(term);
 }
 return g;
};
const norm=(v,K,p)=>{
 const d=K.length-1;
 const a=Array.from({length:d},()=>Array(d).fill(0));
 for(let j=0;j<d;j++){
  for(let i=0;i<d;i++)a[i][j]=v[i]??0;
  v=div([0,...v],K,p)[1];
 }
 let ans=1;
 for(let i=0;i<d;i++){
  let k=i;while(k<d&&!a[k][i])k++;
  if(k===d)return 0;
  if(k!==i){[a[k],a[i]]=[a[i],a[k]];ans=(p-ans)%p;}
  const z=a[i][i],inv=mp(z,p-2,p);
  ans=ans*z%p;
  for(let j=i+1;j<d;j++){
    const s=a[j][i]*inv%p;
    for(let l=i;l<d;l++)a[j][l]=(a[j][l]+p-s*a[i][l]%p)%p;
  }
 }
 return ans;
};
let n=2701n**2n;ck(q3(n),"strict Q3");
for(const [p,N,m,e,w,raw] of [[37,5329,3,4,29,22],[73,1369,18,3,42,30]]){
 ck(leads(n,p).join()===[m,e].join(),"exact band");
 const val=norm(fold(N,H(m,p),p),H(m,p),p)*mp(H(m,p).at(-1),N-1,p)%p;
 ck(val===w&&u(BigInt(N),m,p)===raw&&u(BigInt(N),m,p,true)===val&&leg(w,p)===-1,"two independent determinant calculations and negative sign");
 console.log({p,N,m,e,val});
}
for(const [p,N,m,e] of [[37,18769,13,4],[137,1369,9,3]]){
 const m2=25694761n;ck(q3(m2)&&leads(m2,p).join()===[m,e].join(),"strict control bands");
 const val=norm(fold(N,H(m,p),p),H(m,p),p)*mp(H(m,p).at(-1),N-1,p)%p;
 ck(val===(p===37?3:89)&&u(BigInt(N),m,p,true)===val&&leg(val,p)===(p===37?1:-1),"strict control signs");console.log({control:p,val});
}
ck(leg(37,137)===1&&leg(137,37)===1,"control mutual quadratic residues");
ck(leg(37,73)===1&&leg(73,37)===1,"mutual quadratic residues");
ck(leg(53,97)===1&&leg(97,53)===1,"second mutual quadratic residues");
for(const [p,N,m,e,w] of [[53,9409,3,4,51],[97,2809,28,3,82]]){
 const m2=26429881n;ck(q3(m2)&&leads(m2,p).join()===[m,e].join(),"second bands");
 const val=norm(fold(N,H(m,p),p),H(m,p),p)*mp(H(m,p).at(-1),N-1,p)%p;
 ck(val===w&&u(BigInt(N),m,p,true)===val&&leg(val,p)===-1,"second anchor signs");
 console.log({second:p,val});
}
// Exact integer determinant data: test higher modulus, not just Euler signs.
let co=0,sh=0;
for(const [n,d,rs] of [[21,21,[3,7]],[63,21,[3,7]],[63,63,[3,7]],[81,81,[3]],[45,45,[3,5]],[147,147,[3,7]],[55,55,[5,11]],[165,55,[5,11]],[189,63,[3,7]]]){
 const R=IDnorm(n,d);ck(R>0n,"positive actual norm");
 for(const q of rs){let U=R,v=0,qB=BigInt(q),Qa=qB;
 while(U%qB===0n) {U/=qB;v++};
 while(BigInt(d)%(Qa*qB)===0n)Qa*=qB;
 ck(U%Qa===1n,"conductor prime-power congruence");
 if(U%(Qa*qB)!==1n)sh++;
 co++;
 console.log({n,d,q,v,modulus:Number(Qa),next:Number(U%(Qa*qB))});
 }
}
ck(sh>0,"nonextendible next digit controls");
const lcm=(a,b)=>a/Ig(a,b)*b;
let L=73n;for(let i=1n;i<=18n;i++)L=lcm(L,73n**i-1n);
ck(L%37n===0n&&(L/37n)%37n!==0n,"37-saturation by exponent 2");
console.log("PASS:",co,"integer norm controls;",sh,"next digit nontrivial; exponent period bits",L.toString(2).length);

const powerMod=(a,k,m)=>{let r=1n;for(;k;k>>=1n){if(k&1n)r=r*a%m;a=a*a%m}return r};
const E=73n**12n-1n,M=E/37n,T=295630500n;
ck(E===22902048046490258711520n&&E%37n===0n&&M%37n!==0n,"explicit exponent period factors");
ck(xpow(E,mul([72,1],H(18,73),73),73).join()==="1","exact exponent period identity");
ck(powerMod(1369n,T,M)===1n,"CRT return exponent");
ck(T===2n**2n*3n*5n**3n*11n*19n*23n*41n,"return exponent factorization");
for(const p of [2n,3n,5n,11n,19n,23n,41n])if(T%p===0n)
 ck(powerMod(1369n,T/p,M)!==1n,"explicit multiplier has exact order");
// Integer interval logarithms from ln((1+t)/(1-t)); no floating-point comparison.
const S=10n**75n;
const atanhLog=(a,b)=>{
 const x=a-b,y=a+b,x2=x*x,y2=y*y;
 let u=x,v=y,z=0n;
 for(let k=0;k<80;k++){z+=2n*S*u/(BigInt(2*k+1)*v);u*=x2;v*=y2;}
 const num=2n*S*u*y2,den=161n*v*(y2-x2);
 return [z,z+80n+(num+den-1n)/den];
};
const binary=atanhLog(2n,1n);
const lr=(a,b)=>{
 let k=0n;while(a>=2n*b){b*=2n;k++}
 const w=atanhLog(a,b);return w.map((x,i)=>x+k*binary[i]);
};
const p37=lr(37n,1n),p73=lr(73n,1n),bLo=lr(3n,2n),bHi=lr(7n,4n),
 rLo=lr(18n,1n),rHi=lr(19n,1n);
const classify=(X,P,L,H)=>{
 const a=X[0]/P[1],b=X[1]/P[0];ck(a===b,"certain leading exponent");
 const lo=X[0]-a*P[1],hi=X[1]-a*P[0];
 if(lo>L[1]&&hi<H[0])return [true,a];
 ck(hi<L[0]||lo>H[1],"certain excluded band");
 return [false,a];
};
let found=[];
for(let j=1n;j<=53n;j++){
 const a=1n+T*j,X=p37.map((x,i)=>2n*(a*x+p73[i]));
 const [q,k]=classify(X,binary,bLo,bHi),[b,e]=classify(X,p73,rLo,rHi);
 if(q&&b)found.push([j,a,k,e].join(","));
}
ck(found.join(";")==="53,15668416501,163247770162,26373569817","first explicit nonseed with both bands");
console.log("Second tower example: j=53; prime exponent 31336833002; binary and 73 exponents verified by integer intervals.");

const gapM=15000000n,gapK=163247770162n;
ck(gapM<(1n<<24n)&&2n*24n<gapK&&24n+(5329n-1n)*(2n*gapM+24n)<gapK,"verified forbidden-window height margins");
