// Check the exact order labels of the complete lower masks of PR #532.
const ck=(b,s)=>{if(!b)throw Error(s);};
const pow=(x,k,p)=>{let z=1;for(;k;k>>=1){if(k&1)z=z*x%p;x=x*x%p;}return z;};
const order=(x,p,N)=>{for(let d=3;d<=N;d*=3)if(pow(x,d,p)===1)return d;throw Error("station root order");};
const lead=(n,p)=>{let x=n;while(x>=p)x=Math.floor(x/p);return x;};
for(const [n,N,band,rows,expected] of [
 [1750329,729,2,[[73,4],[223,183]],[9]],
 [26040609,531441,4,[[19,9,11],[26479,2295],[39367,10447,11545],[57097,44513],[472393,343516],[481141,316491],[8503057,5104474]],[3,2187,59049,531441]]
]){
 ck(lead(n,3)===1&&lead(n,7)===band,"ramified and probe bands");
 const low=new Map();
 for(const [p,...xs] of rows){
  ck(p%3===1&&pow(p%7,3,7)===6,"inert seven class");
  for(const z of xs){const d=order(z,p,N);low.set(d,(low.get(d)??0)^1);}
 }
 const need=[];
 for(let d=3;d<=N;d*=3){
  const root=band===2?5:3,z=pow(root,d/3,7);
  const unit=(1+z+z*z)%7;
  if(band===4)ck((1+6+6*6)%7===1,"negative identity companion");
  const t=pow(unit,3,7);
  ck(t===(d===3?6:1),"one negative total level");
  if((t===6?1:0)^(low.get(d)??0))need.push(d);
 }
 ck(need.join()===expected.join(),"odd number of upper witnesses in exact levels");
 console.log({n,oddUpperConductorLevels:need});
}
