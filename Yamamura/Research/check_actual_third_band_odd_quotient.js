'use strict';
const check=(a,b)=>{if(!a)throw Error(b);};

const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const mk=p=>{
 const mod=a=>(a%p+p)%p,inv=a=>{for(let t=1;t<p;t++)if(mod(a*t)===1)return t;throw Error('inverse');};
 const c=mod(3*inv(2)),D=mod(c*c-12);
 const leg=a=>{a=mod(a);if(!a)return null;for(let t=1;t<p;t++)if(mod(t*t)===a)return 0;return 1;};
 const mul=([a,b],[x,y])=>[mod(a*x-3*b*y),mod(a*y+b*x-c*b*y)];
 const pow=(a,n)=>{let v=[1,0];while(n){if(n%2)v=mul(v,a);a=mul(a,a);n=Math.floor(n/2);}return v;};
 const norm=([a,b])=>mod(a*a-c*a*b+3*b*b);
 const f=e=>{const [a,b]=pow([0,1],e);return leg(norm([a-1,b]));};
 const roots=[];for(let i=0;i<p;i++)if(mod(i*i+c*i+3)===0)roots.push(i);
 const ord=(a)=>{
  let v=mul(a,[1,0]),i=1;while(v[0]!==1||v[1]!==0){v=mul(v,a);i++;if(i>p*p)return null;}return i;
 };
 return {p,c,D,leg,mul,pow,norm,f,roots,order:ord([0,1])};
};

const isPrime=p=>{if(p<2)return false;for(let q=2;q*q<=p;q++)if(p%q===0)return false;return true;};
const divs=n=>{const a=[];for(let j=1;j*j<=n;j++)if(n%j===0){a.push(j);if(n!==j*j)a.push(n/j);}return a;};
const mu=n=>{let s=1;for(let q=2;q*q<=n;q++)if(n%q===0){n/=q;s=-s;if(n%q===0)return 0;}return n>1?-s:s;};
const sq=n=>{if(n<2n)return n;let v=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const w=(v+n/v)/2n;if(w>=v)return v;v=w;}};
const ceilDiv=(a,b)=>(a+b-1n)/b;
const pick=(d,p0=19,L0=360)=>{
 const p=BigInt(p0),M=2n*BigInt(L0)*p*d;
 for(let e=1;e<200;e++){
  const pe=p**BigInt(e),L=3n*pe,U=4n*pe;
  const k0=L.toString(2).length-1,k1=U.toString(2).length-1;
  for(let k=k0;k<=k1;k++){
   const q=1n<<BigInt(k),a=(3n*q)/2n+1n,A=a>L?a:L,b=7n*q/4n,B=b<U?b:U;
   if(A>=B)continue;
   const v=ceilDiv(A,d*d),f=sq(v),l=f*f<v?f+1n:f;
   const h=sq((B-1n)/(d*d)),r=1n+ceilDiv(l-1n,M)*M;
   if(r<=h)return {r,e,k,n:d*d*r*r,power:pe};
  }
 }
 throw Error('no parameter');
};
const p=19,A=mk(p),mod=x=>(x%19+19)%19;
check(A.c===11&&A.D===14&&A.roots.length===0&&A.leg(14)===1,'actual irreducible polynomial');
check([7,14].map(x=>mod(x*x+11*x+3)).join(',')==='15,11','old roots not actual');
const z=[0,1],same=(a,b)=>a.join(',')===b.join(',');
check(same(A.pow(z,360),[1,0])&&[180,120,72].every(k=>!same(A.pow(z,k),[1,0])),'order 360');
const Tr=[2,8];
for(let e=2;e<=360;e++)Tr.push(mod(8*Tr[e-1]-3*Tr[e-2]));
let traceCount=0,T=1;
const values=[];
for(let e=0;e<360;e++){
 const w=A.pow(z,e),v=A.norm([w[0]-1,w[1]]);
 check(v===mod(T-Tr[e]+1),'independent trace recurrence');
 values.push(v);T=mod(3*T);traceCount++;
}
check(A.norm([-1,1])===15&&15*14%19===1,'normalized complementary scalar');
const full=e=>mod(values[e%360]*14),bit=e=>A.leg(values[e%360]);
const squareResidues=[...new Set(Array.from({length:180},(_,i)=>(2*i+1)**2%360))].sort((a,b)=>a-b);
check(squareResidues.filter(e=>A.leg(full(e))).join(',')==='9,25,81,121,145,169,225','exact odd-square Q19 classes');
const old=436088621080225n;

const oldQ=1n<<BigInt(old.toString(2).length-1);let oldP=1n;while(19n*oldP<=old)oldP*=19n;
check(old===(4715n*4429n)**2n&&6n*oldQ<4n*old&&4n*old<7n*oldQ&&old/oldP===3n,'old actual degree hypotheses');
check(Number(old%360n)===145&&full(145)===12&&A.leg(full(145))===1,'old full-class assertion reverses');
const factorBit=d=>divs(d).reduce((s,k)=>mu(k)?s^bit(d/k):s,0);

const oldDs=[5,23,41,43,103].reduce((v,p)=>v.flatMap(d=>[d,d*p,d*p*p]),[1]);
const oldBlock=[5,23,41].reduce((v,p)=>v.flatMap(d=>[d*p,d*p*p]),[1]);
check(oldDs.length===243&&factorBit(4715)===1&&oldBlock.reduce((x,d)=>x^factorBit(d),0)===1,'old individual and block actually agree');
check(oldDs.filter(d=>d>1).reduce((x,d)=>x^factorBit(d),0)===1,'old total independently checked over all 242 factors');
const Z=[[],[18,1]];let cyclo=0;
for(let d=2;d<=301;d++){
 let W=Array(d+1).fill(0);W[d]=1;W[0]=18;
 for(const e of divs(d).filter(e=>e<d).sort((a,b)=>a-b)){
  const B=Z[e],q=Array(W.length-B.length+1).fill(0);
  for(let k=q.length-1;k>=0;k--){q[k]=W[k+B.length-1];for(let j=0;j<B.length;j++)W[j+k]=mod(W[j+k]-q[k]*B[j]);}
  check(W.every(x=>x===0),'cyclotomic exact division');W=q;
 }
 Z[d]=W;
 if(d%2){
  let w=[0,0];for(let k=W.length-1;k>=0;k--){w=A.mul(w,z);w[0]=mod(w[0]+W[k]);}
  check(A.leg(A.norm(w))===factorBit(d),'direct cyclotomic norm agrees');
  cyclo++;
 }
}
const a=121;check(a*a%360===241&&a*241%360===1,'order 3 translation');
const word=[bit(1),bit(a),bit(241)];check(word.join(',')==='1,0,1','odd quotient profile');
const diff=(w,k)=>w.map((x,j)=>x^w[(j+k)%3]);
let D=word,E=word;
for(let j=1;j<=60;j++){
 D=diff(D,1);E=diff(E,2);
 check(D[0]===+(j%3!==2)&&E[0]===+(j%3!==1),'individual / exact support recurrence');
}
const qs=[];for(let k=121;qs.length<8;k+=360)if(isPrime(k))qs.push(k);
check(qs.join(',')==='1201,2281,3001,3361,4441,4801,5521,5881','actual prime controls');
const eResidue=(k)=>k%3===0?1:k%3===1?121:241;
const termMask=(S,j)=>{
 const k=S.toString(2).replaceAll('0','').length;
 if(!k)return 0;
 let v=0;
 // Exact Möbius evaluation (exponents all equal one or two in this profile).
 for(let t=S;;t=(t-1)&S){
  const w=t.toString(2).replaceAll('0','').length; // exponent-two prime set
  for(let z=S;;z=(z-1)&S){
   const l=z.toString(2).replaceAll('0','').length;
   v^=bit(eResidue(k+w-l));
   if(!z)break;
  }
  if(!t)break;
 }
 return v;
};
const cases=[];
let d=1n,blocks=0;
for(let j=1;j<=qs.length;j++){
 d*=BigInt(qs[j-1]);if(j<2)continue;
 const {r,n,e,k,power}=pick(d),Q=1n<<BigInt(k);
 check(n===d*d*r*r&&r%(720n*19n*d)===1n,'exact square, order class and prime supports');
 check(3n*power<=n&&n<4n*power&&6n*Q<4n*n&&4n*n<7n*Q,'strict Q3 and actual band 3');
 let distinct=0;for(let mask=1;mask<(1<<j);mask++){
  const l=mask.toString(2).replaceAll('0','').length;
  const v=termMask(mask,j);check(v===+(l%3!==1),'exact independent Möbius block sum');
  distinct+=v;blocks++;
 }
 check(distinct>=2**(j-2)&&A.leg(full(Number(n%360n)))===+(j%3===2),'many mixed blocks and full class');
 if(j%3===0)check(distinct>0&&A.leg(full(Number(n%360n)))===0,'genuine local cancellation');
 cases.push({j,d:String(d),r:String(r),e,k,n:String(n),distinct,whole:full(Number(n%360n))});
}

const B=mk(29),zz=[0,1];
check(B.c===16&&B.roots.length===0&&same(B.pow(zz,280),[1,0])&&[140,56,40].every(k=>!same(B.pow(zz,k),[1,0])),'independent p=29 root and order');
check(81*81%280===121&&81*121%280===1&&[1,81,121].map(B.f).join(',')==='0,1,0','independent odd three-cycle at 29');
const qs29=[];for(let j=81;qs29.length<3;j+=280)if(isPrime(j))qs29.push(j);
const d29=qs29.reduce((z,x)=>z*BigInt(x),1n),z29=pick(d29,29,280),q29=1n<<BigInt(z29.k);
check(z29.n%(280n*29n)%29n!==0n&&z29.n%280n===1n&&z29.n/z29.power===3n&&6n*q29<4n*z29.n&&4n*z29.n<7n*q29,'real strict Q3 p=29 control');
check(B.f(81)^B.f(121),'actual p=29 three-prime conductor survives');
const control29={qs:qs29,d:String(d29),n:String(z29.n),e:z29.e};
console.log(JSON.stringify({control29,traceCount,cyclo,blocks,oldActualUnit:full(145),squareClasses:squareResidues.map(x=>[x,full(x)]),cases}));
