"use strict";
// Exact finite controls for the growing even-moment estimate.
function ck(x,s){if(!x)throw Error(s);}
function pow(a,k,p){let v=1;while(k){if(k%2)v=v*a%p;a=a*a%p;k=Math.floor(k/2);}return v;}
function fac(n){let a=[];for(let j=2;j*j<=n;j++)if(n%j===0){let e=0;while(n%j===0){n/=j;e++;}a.push([j,e]);}if(n>1)a.push([n,1]);return a;}
function order(p){let o=p-1;for(const [q] of fac(o))while(o%q===0&&pow(2,o/q,p)===1)o/=q;return o;}
function chi(x,p){x=(x%p+p)%p;if(!x)return 0;return pow(x,(p-1)/2,p)===1?1:-1;}
function run(){
 let B=150000,prime=new Uint8Array(B+1);prime.fill(1,2);
 for(let i=2;i*i<=B;i++)if(prime[i])for(let j=i*i;j<=B;j+=i)prime[j]=0;
 let pairs=0,tables=0,points=0,signchecks=0,nonvacuous=0,tuplechecks=0;
 for(let p=5;p<=B&&pairs<24;p++)if(prime[p]){
  const o=order(p),f=fac(o),Q=f[f.length-1][0];
  if(Q<=p**.55)continue;
  const rs=f.filter(([r,e])=>r>=11&&r!==Q&&e===1&&(p-1)%(r*r)!==0);
  if(!rs.length)continue;
  let r=rs[0][0],g=pow(2,o/r,p),z=pow(2,o/Q,p);
  ck(pow(g,r,p)===1&&g!==1&&pow(z,Q,p)===1&&z!==1,"orders");
  const V=[...new Set(Array.from({length:r},(_,j)=>j*j%r))],J=V.length;
  ck(J===(r+1)/2,"quadratic image");
  const a=V.map(v=>pow(g,v,p));
  let s=BigInt(Math.ceil(Math.sqrt(p))+1),q=BigInt(Q),j=BigInt(J);
  for(const u of [1,2,3]){
   let mom=[0n,0n,0n],bad=0,cur=u;
   for(let i=0;i<Q;i++){
    let w=0,zeros=0,neg=0;
    for(const x of a){let c=chi(3*(1+cur*x),p);w+=c;zeros+=c===0;neg+=c===-1;}
    ck(zeros<=1,"unique zero");if(2*Math.abs(w)>J)bad++;
    else {
     ck(8*neg>=J,"negative signs");
     let count=0;for(let t=0;t<r;t++)if(chi(3*(1+cur*pow(g,t*t%r,p)),p)===-1)count++;
     ck(16*count>=r,"pullback");signchecks++;
    }
    let w2=BigInt(w*w),v=w2;for(let k=0;k<3;k++){mom[k]+=v;v*=w2;}
    cur=cur*z%p;points++;
   }
   ck(cur===u,"coset closes");
   for(let h=1;h<=3;h++){
    let H=BigInt(h),main=(2n*H)**H*j**H,err=(4n*H+2n)*s;
    ck(mom[h-1]<=q*main+j**(2n*H)*err,"even moment");
    let denom=q*j**(2n*H),num=4n**H*(q*main+j**(2n*H)*err);
    ck(BigInt(bad)*j**(2n*H)<=num,"tail bound");
    if(num<denom)nonvacuous++;
    tables++;
   }
  }
  pairs++;
 }
 // Enumerate all tuples in the pairing upper bound independently.
 for(let J=2;J<=6;J++)for(let h=1;h<=3;h++){
  let total=J**(2*h),even=0;
  for(let a=0;a<total;a++){let t=a,c=Array(J).fill(0);for(let k=0;k<2*h;k++){c[t%J]++;t=Math.floor(t/J);}if(c.every(x=>x%2===0))even++;}
  let bound=J**h;for(let k=1;k<=h;k++)bound*=2*k-1;
  ck(even<=bound&&bound<=(2*h*J)**h,"pairings");tuplechecks++;
 }
 console.log(JSON.stringify({pairs,tables,points,signchecks,nonvacuous,tuplechecks}));
}
run();
