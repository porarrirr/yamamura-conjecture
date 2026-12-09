"use strict";
function ck(b,m){if(!b)throw Error(m)}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function pow(x,e,p){let a=1;for(;e;e=Math.floor(e/2),x=x*x%p)if(e%2)a=a*x%p;return a}
function factor(n){const f=[];for(let d=2;d*d<=n;d++)if(n%d===0){f.push(d);while(n%d===0)n/=d}if(n>1)f.push(n);return f}
function prime(n){return n>1&&factor(n).length===1&&factor(n)[0]===n}
function ord(x,p){let n=p-1;for(const d of factor(n))while(n%d===0&&pow(x,n/d,p)===1)n/=d;return n}
function row(p){
 if(p%12!==7||!prime(p))return null;
 const u=pow((p-39%p)%p,(p+1)/4,p);
 if((u*u+39)%p||!u)return null;
 const inv4=pow(4,p-2,p),roots=[((u-3+p)*inv4)%p,((2*p-u-3)*inv4)%p],orders=roots.map(x=>ord(x,p));
 const L=orders[0]/gcd(...orders)*orders[1];
 ck(roots.every(x=>(2*x*x+3*x+6)%p===0)&&L%2===0,"split roots");
 if(factor(L).some(d=>d!==2&&d%4!==1))return null;
 return {p,roots,orders,L};
}
function scan(bound){
 let out=[];for(let p=7;p<bound;p+=12){const x=row(p);if(x)out.push(x)}return out;
}
function cluster(A){
 let best=null;
 for(let Q=16;Q<4*1e6;Q*=2){
   let ends=[3*Q/2,...A.map(x=>3*x.p).filter(x=>3*Q/2<=x&&x<7*Q/4)];
   for(const lo of ends){
    let chosen=[],hi=7*Q/4;
    for(const v of A){
      if(3*v.p>lo||4*v.p<=lo||chosen.some(w=>gcd(v.L/2,w.L/2)>1||v.L%w.p===0||w.L%v.p===0))continue;
      hi=Math.min(hi,4*v.p);chosen.push(v);
    }
    if(!best||chosen.length>best.chosen.length)best={lo,hi,Q,chosen};
   }
 }return best;
}

function quotientNorm(n,p){
 const inv2=pow(2,p-2,p),A=(p-3*inv2%p)%p,B=p-3;
 const m=(x,y)=>{
   let a=x[1]*y[1]%p;
   return [(x[0]*y[0]+B*a)%p,(x[0]*y[1]+x[1]*y[0]+A*a)%p];
 };
 function geom(k){
   if(!k)return [[1,0],[0,0]];
   let [x,u]=geom(Math.floor(k/2)),v=m(x,u),r=m(x,x);
   let s=[(u[0]+v[0])%p,(u[1]+v[1])%p];
   if(k%2){s=[(s[0]+r[0])%p,(s[1]+r[1])%p];r=m(r,[0,1])}
   return [r,s];
 }
 let [u,v]=geom(n)[1];
 return ((u*u+A*u*v+3*v*v)%p+p)%p;
}
function cert(){
 const A=scan(500000),C=cluster(A),list=C.chosen;
 ck(A.length===101&&C.Q===524288&&C.lo===801597&&C.hi===817756&&list.length===14,"fixed cluster");
 const anchor=810000;
 ck(C.lo<anchor&&anchor<C.hi&&3*C.Q<2*anchor&&4*anchor<7*C.Q,"strict hard-quarter anchor");
 const rows=[];
 for(const z of list){
  const {p,L,roots}=z,D=L/2;
  let s=1;while(s<D&&(s*s+1)%D!==0)s++;
  ck(s<D,"square congruence");if(s%2===0)s+=D;
  ck((s*s+1)%L===0&&pow(3,(p-1)/2,p)===p-1,"witness class");
  const g=roots.map(x=>pow(x,p-2,p)*(p-1)%p);
  ck(roots.every((x,i)=>pow(x,s*s,p)===pow(x,p-2,p)&&((pow(x,s*s,p)-1+p)%p)*pow((x-1+p)%p,p-2,p)%p===g[i]),"independent geometric evaluation");
  ck(g[0]*g[1]%p===pow(3,p-2,p),"third-band norm");
  rows.push({p,L,s});
 }
 const actual=[[2,183],[3,1815],[4,20073]].map(([e,s])=>{
   const p=103,n=s*s,q=p**e;
   ck(3*q<=n&&n<4*q&&s%p!==0,"actual band");
   const u=quotientNorm(n,p);
   ck(u===pow(3,p-2,p)&&pow(u,(p-1)/2,p)===p-1,"quotient norm");
   const Q=2**Math.floor(Math.log2(n));
   return {e,s,n,u,hard:3*Q<2*n&&4*n<7*Q};
 });
 return {candidates:A.length,anchor,Q:C.Q,lo:C.lo,hi:C.hi,rows,actual};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(cert(),null,2));
