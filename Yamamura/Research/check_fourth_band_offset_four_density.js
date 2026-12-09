"use strict";
const mod=(x,p)=>(x%p+p)%p;
function assert(b,m){if(!b)throw Error(m)}
function prime(p){if(p<2)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
function pow(a,k,one,mul){let z=one;while(k){if(k%2)z=mul(z,a);a=mul(a,a);k=Math.floor(k/2);}return z;}
function model(p){
 const mm=(a,b)=>mod(a*b,p), inv=x=>pow(x,p-2,1,mm), chi=x=>{let c=pow(x,(p-1)/2,1,mm);return c===p-1?-1:c;};
 const b=[12,6,4].map(x=>mm(x,inv(3)));
 const e=[1,0,0],x=[0,1,0],x2=[0,0,1];
 const add=(a,b)=>a.map((v,i)=>mod(v+b[i],p)),sub=(a,b)=>a.map((v,i)=>mod(v-b[i],p));
 const mul=(A,B)=>{const z=Array(5).fill(0);for(let i=0;i<3;i++)for(let j=0;j<3;j++)z[i+j]=mod(z[i+j]+A[i]*B[j],p);
 for(let j=4;j>=3;j--)for(let i=0;i<3;i++)z[j-3+i]=mod(z[j-3+i]-z[j]*b[i],p);return z.slice(0,3);};
 function norm(A){const [a,b,c]=A,[d,g,h]=mul(A,x),[f,i,j]=mul(A,x2);
  return mod(mm(a,mod(mm(g,j)-mm(h,i),p))-mm(d,mod(mm(b,j)-mm(c,i),p))+mm(f,mod(mm(b,h)-mm(c,g),p)),p);}
 function geom(k){if(!k)return [e,[0,0,0]];const [w,h]=geom(Math.floor(k/2)),v=mul(w,w),s=add(h,mul(w,h));return k%2?[mul(v,x),add(s,v)]:[v,s];}
 function type(){
  // Rank of multiplication by x^p-x equals 3 minus the number of linear roots.
  const v=sub(pow(x,p,e,mul),x), rows=[v,mul(v,x),mul(v,x2)].map(a=>a.slice());
  let k=0;for(let j=0;j<3;j++){let i=k;while(i<3&&!rows[i][j])i++;if(i===3)continue;
   [rows[i],rows[k]]=[rows[k],rows[i]];const I=inv(rows[k][j]);for(let i=k+1;i<3;i++){const c=mm(rows[i][j],I);for(let z=j;z<3;z++)rows[i][z]=mod(rows[i][z]-mm(c,rows[k][z]),p);}k++;}
  return 3-k;
 }
 function artificial(a){
  const u=mod(4*inv(3)+a,p),v=mod(-4*inv(a),p),D=mod(u*u-4*v,p);
  let s0=2,s1=mod(-u,p);for(let i=2;i<=9;i++)[s0,s1]=[s1,mod(-mm(u,s1)-mm(v,s0),p)];
  const v4=pow(v,4,1,mm), B=mm(mod(mm(v4,1+v)-s1,p),inv(mm(v4,1+u+v)));
  return {D,chiD:chi(D),B,chiB:chi(B)};
 }
 const v=sub(pow(x,4,e,mul),pow(pow(x,p,e,mul),5,e,mul));
 const W=mm(norm(v),inv(mm(norm(pow(x,4,e,mul)),norm(sub(e,x)))));
 const R=norm(geom(5*p-4)[1]);
 assert(W===R,"Frobenius/doubling");
 return {p,R,ch:chi(R),type:type(),artificial};
}
function hard(n){const Q=2**Math.floor(Math.log2(n));return 2*n>=3*Q&&4*n<7*Q;}
function replay(){
 const sign={},types={},census={},examples={};let checks=0;
 for(let p=17;p<=14000;p+=8)if(p!==73&&prime(p)){
  const z=model(p);checks++;const j=[z.type,z.ch].join(",");types[j]??=[p,z.R];census[j]=(census[j]??0)+1;
  assert(z.type===0||z.type===1||z.type===3,"separable types");if(z.type===3)assert(z.R===1,"split sign");
  if(z.type)for(let a=1;a<p;a++)if(mod(((3*a+4)*a+6)*a+12,p)===0){const w=z.artificial(a);sign[[w.chiD,w.chiB].join(",")]??={p,a,...w};if(z.type===1)assert(w.B===z.R,"quadratic trace");}
 }
 for(let s=9;s<6000;s+=2){
  const n=s*s;if(!hard(n)||(n+4)%5)continue;const p=(n+4)/5;
  if(!prime(p)||p===73||p>5e6)continue;const z=model(p);checks++;
  if(z.ch===-1)examples[z.type]??=[s,n,p,z.R];
  if(examples[0]&&examples[1])break;
 }
 assert(Array.from({length:13},(_,a)=>a).every(a=>mod(((3*a+4)*a+6)*a+12,13)),"irreducibility at 13");
 assert(sign["-1,1"].p===137&&sign["1,-1"].p===257&&types["0,-1"].join()==="41,34","field-independence controls");
 assert(examples[0].join()==="21,441,89,33"&&examples[1].join()==="41,1681,337,116","hard seeds");
 return {checks,sign,types,census,examples};
}
console.log(JSON.stringify(replay(),null,2));
