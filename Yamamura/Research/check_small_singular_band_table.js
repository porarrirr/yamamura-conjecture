
const check=(b,s)=>{if(!b)throw Error(s);};
const pow=(a,e,p)=>{let x=1;while(e){if(e%2)x=x*a%p;a=a*a%p;e=Math.floor(e/2);}return x;};
const g=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const val=(a,q)=>{let e=0;while(a%q===0){a/=q;e++;}return e;};
const lg=(m,q)=>{let e=0;while(m>=q){m=Math.floor(m/q);e++;}return e;};
const mod=(x,p)=>(x%p+p)%p;
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const rem=(a,b,p)=>{a=a.slice();const u=pow(b.at(-1),p-2,p);while(a.length>=b.length){let i=a.length-b.length,w=a.at(-1)*u%p;for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-w*b[j],p);trim(a);}return a;};
const gcd=(a,b,p)=>{while(b.length)[a,b]=[b,rem(a,b,p)];const v=pow(a.at(-1),p-2,p);return a.map(x=>x*v%p);};
const xpower=(K,H,p)=>{
 const mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
 return rem(trim(c.map(x=>x%p)),H,p);};
 K=BigInt(K);let a=[0,1],b=[1];
 while(K){if(K&1n)b=mul(b,a);K>>=1n;if(K)a=mul(a,a);}return b;
};
const divideX1=(a,p)=>{const c=Array(a.length-1);let v=a.at(-1);
 for(let j=c.length-1;j>=0;j--){c[j]=v;v=mod(a[j]+v,p);}check(!v,"X−1 exact");return c;};
const digits=(p,m,z,inv)=>{
 const pp=p*p,zz=pow(z,p,pp);let full=0,w=1;
 for(let j=1;j<p;j++){w=w*z%p;full=(full+w*inv[j])%p;}
 let g=0,top=0,b=1,c=1;for(let j=1;j<=m;j++){
  g=(g+b)%p;b=b*z%p;c=c*zz%pp;top=(top+c*pow(j,p*(p-1)-1,pp))%pp;
 }check(top%p===0,"station");
 const base=(top/p+full*g)%p;
 let s=0,x=1,e1=[],e2=[];
 for(let k=0;k<p;k++){
  if(k){x=x*z%p;s=(s+x*inv[k])%p;}
  const v=(base+b*s)%p;if(v===p-1)e1.push(k);if(v===0)e2.push(k);
 }
 return {base,mult:b,e1,e2};
};
const scan=(bound)=>{
 let out=[],tests=0;
 for(let p=43;p<=bound;p+=42){
  let yes=true;for(let q=2;q*q<=p;q++)if(p%q===0){yes=false;break;}if(!yes)continue;
  const up=val(p-1,3),vp=val(p-1,7),K0=3**up*7**vp,inv=Array(p).fill(0),cand=Array.from({length:p},()=>[]);
  for(let j=1;j<p;j++)inv[j]=pow(j,p-2,p);
  for(let z=2;z<p;z++)if(pow(z,K0,p)===1){
   let r=1,s=0;
   for(let m=1;m<p;m++){r=r*z%p;s=(s+r*inv[m])%p;if(s===0)cand[m].push(z);}
  }
  for(let m=2;m<p;m++)if(cand[m].length===1){
   tests++;const a=up+lg(m-1,3),b=vp+lg(m-1,7),K=3**a*7**b,H=inv.slice(1,m+1),f=xpower(K,H,p);
   f[0]=mod((f[0]??0)-1,p);let mask=gcd(H,trim(f),p);if(mask.reduce((s,v)=>mod(s+v,p),0)===0)mask=divideX1(mask,p);
   const z=cand[m][0];if(mask.length!==2||mask[0]!==p-z)continue;
   const d=digits(p,m,z,inv);
   if(d.e2.length===0){
    let ord=1;while(pow(z,ord,p)!==1)ord++;
    check(K0%ord===0&&ord>1&&(p-1)%ord===0,"certified supported order");
    out.push({p,m,z,a,b,ord,...d});
   }
  }
 }return {tests,out};
};

const result=scan(500),by=new Map();
for(const row of result.out){
 if(!by.has(row.p))by.set(row.p,new Map());
 by.get(row.p).set(row.m,row);
}
check(result.tests===260&&result.out.length===82,"complete declared catalog");
console.log({tested:result.tests,certified:result.out.length,
 byPrime:[...by].map(([p,v])=>({p,rows:v.size,leading:[...v.keys()]}))});
const nrows=128,NMAX=3n**BigInt(2*nrows)*7n**BigInt(2*nrows);
const powers=[...by].map(([p,v])=>{
 const q=BigInt(p),a=[1n];while(a.at(-1)<=NMAX)a.push(a.at(-1)*q);
 return {p,q,v,a,total:0,exclusive:0};
});
let hard=0,covered=0,secondOnly=0;
const out=[],holes=[],firstPerPrime=new Map(),max=[0,0];
for(let u=1,a=9n;u<=nrows;u++,a*=9n)
 for(let v=1,b=49n;v<=nrows;v++,b*=49n){
  const n=a*b,Q=1n<<BigInt(n.toString(2).length-1);
  if(2n*n<3n*Q||4n*n>=7n*Q)continue;hard++;
  const good=[];
  for(const data of powers){
   const {p,q,v:bands,a:pp}=data;
   let lo=0,hi=pp.length-1;while(lo+1<hi){const j=(lo+hi)>>1;if(pp[j]<=n)lo=j;else hi=j;}
   const t=bands.get(Number(n/pp[lo]));
   if(!t||lo<1||n%BigInt(t.ord))continue;
   if(lo===1&&t.e1.includes(Number(n%q)))continue;
   data.total++;good.push(p);
   if(!firstPerPrime.has(p))firstPerPrime.set(p,{u,v,e:lo,m:t.m,n:String(n)});
  }
  if(good.length){
   covered++;if(good.length>max[0]){max[0]=good.length;max[1]=[u,v];}
   if(good.length===1)powers.find(x=>x.p===good[0]).exclusive++;
   if(!good.includes(43))secondOnly++;
  }else if(holes.length<12)holes.push({u,v,n:String(n)});
 }
console.log({box:nrows,hard,covered,newWithoutP43:secondOnly,unresolved:hard-covered,max,
 byPrime:powers.map(x=>[x.p,x.total,x.exclusive,firstPerPrime.get(x.p)]),holes});

const exact=[];
for(const [p,given] of firstPerPrime){
 const {n:sn,m,e}=given,n=BigInt(sn),r=by.get(p).get(m),H=Array.from({length:m},(_,i)=>pow(i+1,p-2,p));
 const a=xpower(n,H,p);a[0]=mod((a[0]??0)-1,p);
 let h=gcd(H,trim(a),p);if(h.reduce((s,x)=>mod(s+x,p),0)===0)h=divideX1(h,p);
 check(h.length===2&&h[0]===p-r.z,"actual full root mask in every exhibited prime");
 const d=Number(n/(BigInt(p)**BigInt(e-1))%BigInt(p)),p2=p*p;
 const w=pow(r.z,p,p2);let upper=e===1?p:0,y=0;
 for(let j=1;j<=m;j++)upper=(upper+pow(w,j,p2)*pow(j,p*(p-1)-1,p2))%p2;
 for(let j=1;j<=m*p+d;j++)if(j%p)y=mod(y+pow(r.z,j,p)*pow(j%p,p-2,p),p);
 const val0=(upper+p*y)%p2;check(val0%p===0&&val0!==0,"independent actual angular digit");
 exact.push({p,u:given.u,v:given.v,d,first:val0/p});
}
console.log({exactFullMaskControls:exact});
