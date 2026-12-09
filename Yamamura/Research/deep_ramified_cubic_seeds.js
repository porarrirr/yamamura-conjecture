"use strict";
function chk(x,s){if(!x)throw Error(s)}
function mod(x,p){return (x%p+p)%p}
function inv(a,p){let b=p,u=1n,v=0n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}chk(a===1n,"inverse");return mod(u,p)}
function field(p,f,P=BigInt(p)){
 const d=f.length-1,one=[1n,...Array(d-1).fill(0n)],zero=Array(d).fill(0n),x=[0n,1n,...Array(d-2).fill(0n)];
 const coeff=f.map(BigInt);
 function add(a,b){return a.map((v,i)=>(v+b[i])%P)}
 function scalar(a,c){return a.map(v=>mod(v*c,P))}
 function mul(a,b){
  const z=Array(2*d-1).fill(0n);
  for(let i=0;i<d;i++)for(let j=0;j<d;j++)z[i+j]+=a[i]*b[j];
  for(let i=z.length-1;i>=d;i--)for(let j=0;j<d;j++)z[i-d+j]-=z[i]*coeff[j];
  return z.slice(0,d).map(x=>mod(x,P));
 }
 function power(a,k){let b=one;for(;k;k>>=1n,a=mul(a,a))if(k&1n)b=mul(b,a);return b}
 const equal=(a,b)=>a.every((v,i)=>v===b[i]);
 return {d,one,zero,x,add,scalar,mul,power,equal};
}
function candidates(p){
 const P=BigInt(p),out=[];
 for(let a=1;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++){
  let irreducible=true;
  for(let x=0;x<p;x++)if((((x+c)*x+b)*x+a)%p===0){irreducible=false;break}
  if(!irreducible)continue;
  const f=[a,b,c,1],F=field(p,f),hits=[];let s=F.zero,z=F.one;
  for(let i=1;i<p;i++){
    z=F.mul(z,F.x);s=F.add(s,F.scalar(z,inv(BigInt(i),P)));
    if(F.equal(s,F.zero))hits.push(i);
  }
  if(!hits.length)continue;
  let d=p**3-1;
  for(let l=2;l<=d;l++)while(d%l===0&&F.equal(F.power(F.x,BigInt(d/l)),F.one))d/=l;
  if(d%2)out.push({p,f,d,hits});
 }
 return out;
}

function scan(row,limit,squares=false){
 const {p,f,d,hits}=row,P=BigInt(p);let hmax=0;
 for(let k=p;k<=limit;k*=p)hmax++;
 const R=hmax+4,M=P**BigInt(R),F=field(p,f,M),t=F.power(F.x,P**BigInt(3*(R-1)));
 chk(F.equal(F.power(t,BigInt(d)),F.one),"Teichmueller lift");
 let h=0,b=1,next=p,scal=1n,z=F.one,B=F.zero,I=0n;
 const out=[];
 for(let m=1;m<=limit;m++){
  if(m===next){h++;b=next;next*=p;scal*=P;B=F.scalar(B,P);I=I*P%M}
  let j=m,q=1n;while(j%p===0){j/=p;q*=P}
  const u=scal/q*inv(BigInt(j),M)%M;
  z=F.mul(z,t);B=F.add(B,F.scalar(z,u));I=(I+u)%M;
  if(m%2===0||m%p===0||m%d||!hits.includes(Math.floor(m/b))||squares&&!Number.isInteger(Math.sqrt(m)))continue;
  const w=scal*P*P;
  if(B.every(x=>x%w===0n)&&I%w!==0n){
    out.push({m,h,p,d,f,Bdigit:B.map(x=>Number(x/w%(P*P))),identity:Number(I%w)});
  }
 }
 return out;
}

function run(){
 const rows=[3,5,7,11,13,17,19].flatMap(candidates);
 chk(rows.length===5,"cubic candidate count");
 return rows.map(row=>{
   const hits=scan(row,500000);
   chk(hits.length===0,"unexpected new candidate");
   return {row,hits};
 });
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));
