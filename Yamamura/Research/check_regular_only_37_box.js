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
const normUnit=(p,m)=> {
 const K=Array.from({length:m},(_,i)=>pow(i+1,p-2,p)),F=mulLocal(K,[p-1,1]);
 function mulLocal(a,b){
  if(!a.length||!b.length)return [];
  const c=Array(a.length+b.length-1).fill(0);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return trim(c.map(x=>x%p));
 }
 const rem0=(a,b)=>rem(a,b,p),scale=(a,v)=>trim(a.map(x=>x*v%p));
 const add=(a,b,k)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)+k*(b[i]??0),p)));
 const div=(a,b)=>{
  a=a.slice();const u=pow(b.at(-1),p-2,p),z=Array(Math.max(0,a.length-b.length+1)).fill(0);
  while(a.length>=b.length){const j=a.length-b.length,w=a.at(-1)*u%p;z[j]=w;for(let k=0;k<b.length;k++)a[j+k]=mod(a[j+k]-w*b[k],p);trim(a);}
  check(!a.length,"exact quotient");return trim(z);
 };
 const polyPow=(a,E,Q)=>{
  let r=[1];while(E){if(E&1n)r=rem0(mulLocal(r,a),Q);E>>=1n;if(E)a=rem0(mulLocal(a,a),Q);}return r;
 };
 const pG=(a,b)=>gcd(a,b,p);
 const S=div(F,pG(F,trim(F.slice(1).map((x,i)=>x*(i+1)%p)))),degrees=[];
 let W=rem0([0,1],S),left=S;
 for(let d=1;left.length>1;d++){
  check(d<=m,"factor degree termination");
  W=polyPow(W,BigInt(p),S);const z=pG(left,add(W,[0,1],-1));
  if(z.length>1){check((z.length-1)%d===0,"distinct factor degrees");degrees.push(d);left=div(left,z);}
 }
 const gB=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 let L=1n;
 for(const d of degrees){const M=BigInt(p)**BigInt(d)-1n;L=L/gB(L,M)*M;}
 L*=BigInt(p);
 const nrm=(G)=>{
  let a=scale(K,pow(K.at(-1),p-2,p)),b=G,s=1;
  while(b.length>1){
   const u=a.length-1,v=b.length-1,r=rem0(a,b);
   if(!r.length)return 0;
   if(u*v%2)s=mod(-s,p);
   s=s*pow(b.at(-1),u+1-r.length,p)%p;[a,b]=[b,r];
  }
  return b.length?s*pow(b[0],a.length-1,p)%p:0;
 };
 const powers=[rem0([0,1],F)];
 const xp=(n)=>{let E=n%L,r=[1],i=0;while(E){
  if(i===powers.length)powers.push(rem0(mulLocal(powers[i-1],powers[i-1]),F));
  if(E&1n)r=rem0(mulLocal(r,powers[i]),F);E>>=1n;i++;
 }return r;};
 return (n,checkFull=false)=>{
  const w=xp(n),t=div(add(w,[1],-1),[p-1,1]),a=nrm(t);
  if(checkFull){
   const t0=div(add(polyPow(rem0([0,1],F),n,F),[1],-1),[p-1,1]);
   check(t.join(",")===t0.join(","),"exact period vs full exponent");
   const d=K.length-1,M=Array.from({length:d},()=>Array(d).fill(0));
   for(let i=0;i<d;i++){
    const a=rem0(Array(i).fill(0).concat(t0),K);
    for(let j=0;j<d;j++)M[j][i]=a[j]??0;
   }
   let D=1;
   for(let i=0;i<d;i++){
    let j=i;while(j<d&&!M[j][i])j++;
    if(j===d){D=0;break;}if(j!==i){[M[j],M[i]]=[M[i],M[j]];D=mod(-D,p);}
    D=D*M[i][i]%p;const iv=pow(M[i][i],p-2,p);
    for(let j=i+1;j<d;j++){const q=M[j][i]*iv%p;for(let k=i;k<d;k++)M[j][k]=mod(M[j][k]-q*M[i][k],p);}
   }
   check(D===a,"resultant vs exact multiplication determinant");
  }
  return a;
 };
};

const BOUND=typeof process==="undefined"?128:Number(process.argv[2]??128);
check(Number.isInteger(BOUND)&&BOUND>0&&BOUND<=1024,"exponent bound");
const LIMIT=BOUND<=128?89:139;
const NMAX=3n**BigInt(2*BOUND)*7n**BigInt(2*BOUND),data=[];
for(let p=5;p<=LIMIT;p+=2)if(p!==7){
 let yes=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){yes=false;break;}if(!yes)continue;
 const z=BigInt(p),a=[1n];while(a.at(-1)<=NMAX)a.push(a.at(-1)*z);
 data.push({p,a,by:new Map(),k:0});
}
let hard=0,hit=0;const holes=[];
for(let u=1,X=9n;u<=BOUND;u++,X*=9n)for(let v=1,Y=49n;v<=BOUND;v++,Y*=49n){
 const n=X*Y,Q=1n<<BigInt(n.toString(2).length-1);
 if(2n*n<3n*Q||4n*n>=7n*Q)continue;hard++;
 let done=false;
 for(const z of data){
  let j=0,k=z.a.length-1;while(j+1<k){const t=(j+k)>>1;if(z.a[t]<=n)j=t;else k=t;}
  const m=Number(n/z.a[j]);if(j===0||m<2)continue;
  if(!z.by.has(m))z.by.set(m,normUnit(z.p,m));
  const fn=z.by.get(m),w=fn(n);
  if(!w||pow(w,(z.p-1)/2,z.p)!==z.p-1)continue;
  if(!z.k)check(fn(n,true)===w,"prime first witness independent verification");
  z.k++;hit++;done=true;break;
 }
 if(!done)holes.push([u,v]);
}
if(BOUND===128)check(hard===3645&&hit===3645,"entire 128-box regular at p<=89");
if(BOUND===256)check(hard===14578&&hit===14578,"entire 256-box regular at p<=139");
console.log({bound:BOUND,hard,hit,holes,counts:data.filter(z=>z.k).map(z=>[z.p,z.k])});
