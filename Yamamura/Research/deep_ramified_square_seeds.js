"use strict";
function chk(b,s){if(!b)throw Error(s)}
function mod(a,p){return (a%p+p)%p}
function inv(a,b){const m=b;let u=1n,v=0n;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}chk(a===1n,"inverse");return mod(u,m)}
function pow(a,e,p){let y=1n;for(;e;e>>=1n,a=a*a%p)if(e&1n)y=y*a%p;return y}
function order(x,p){let k=1,y=x;while(y!==1){y=y*x%p;k++}return k}
function scan(p,limit,squares=true){
  const P=BigInt(p);let hmax=0;for(let k=p;k<=limit;k*=p)hmax++;
  const R=hmax+4,M=P**BigInt(R);
  const roots=[];
  for(let x=1;x<p;x++){let d=order(x,p);if(d%2)roots.push({x,d,t:pow(BigInt(x),P**BigInt(R-1),M),y:1n,B:0n});}
  let h=0,b=1,next=p,scal=1n;const out=[];
  for(let m=1;m<=limit;m++){
    if(m===next){h++;b=next;next*=p;scal*=P;for(const o of roots)o.B=o.B*P%M}
    let j=m,qq=1n;while(j%p===0){j/=p;qq*=P}
    const c=(scal/qq)*inv(BigInt(j),M)%M;
    for(const o of roots){o.y=o.y*o.t%M;o.B=(o.B+c*o.y)%M}
    if(m%2===0||m%p===0||squares&&!Number.isInteger(Math.sqrt(m)))continue;
    const depth=b*p*p,th=BigInt(depth),K=P*P;
    if(roots[0].B%th===0n)continue;
    for(const o of roots.slice(1)){
      if(m%o.d||o.B%th)continue;
      const t=o.t%K,delta=inv(mod(1n-t,K),K);
      const S1=mod(-BigInt(m)*delta,K),S2=mod(-(BigInt(m)**2n)*delta-2n*BigInt(m)*t*delta*delta,K);
      let l2=0n,l3=0n,l1=0n,w=t;
      for(let r=1;r<p;r++){const u=inv(BigInt(r),K);l1=(l1+w*u)%K;l2=(l2+w*u*u)%K;l3=(l3+w*u*u*u)%K;w=w*t%K}
      const second=mod(-S1*l2+P*S2*l3,K);
      const seed=o.B/th%K,C=(seed+second)%K;
      const deriv=mod(BigInt(m)*delta*l1,P);
      out.push({p,m,h,d:o.d,x:o.x,Bdigit:Number(seed),second:Number(second),C:Number(C),deriv:Number(deriv),identityVal:val(roots[0].B,P)});
    }
  }
  return out;
}
function val(a,p){let v=0;chk(a!==0n,"nonzero finite digit");while(a%p===0n){a/=p;v++}return v}

function direct(m,p,x){
 const P=BigInt(p);let h=0;for(let j=p;j<=m;j*=p)h++;
 const scale=P**BigInt(h),M=P**BigInt(h+4),t=pow(BigInt(x),P**BigInt(h+3),M);
 let B=0n,I=0n,D=0n,y=1n,z=1n;
 for(let k=1;k<=m;k++){
    y=y*t%M;
    let j=k,f=1n;while(j%p===0){j/=p;f*=P}
    const u=scale/f*inv(BigInt(j),M)%M;
    B=(B+y*u)%M;I=(I+u)%M;
 }
 for(let k=1;k<=m*p;k++){
    z=z*t%M;
    if(k%p===0)continue;
    D=(D+z*scale*P*inv(BigInt(k),M))%M;
 }
 const w=scale*P*P;
 chk(B%w===0n&&D%w===0n,"deep second-layer values");
 return {Bdigit:Number(B/w),second:Number(D/w),C:Number(((B+D)%M)/w),identityVal:val(I,P)};
}
function run(full=false){
 const cases=[[85,11,3,103,119,101],[475,11,3,116,27,22],[57575,11,3,32,30,62]];
 const controls=[];
 for(const [m,p,x,b,d,c] of cases){
  const row=direct(m,p,x);
  chk(row.Bdigit===b&&row.second===d&&row.C===c&&row.identityVal===1,"direct coefficient checks");
  const scanned=scan(p,m,false).find(o=>o.m===m&&o.x===x);
  chk(scanned&&scanned.Bdigit===b&&scanned.second===d&&scanned.C===c,"closed formula versus direct");
  controls.push(scanned);
 }
 // H_3 mod 11 is X(X-1)(X-3)/3; only the last two roots are nonzero.
 const m=57575,p=11;
 chk(Math.floor(m/p**4)===3&&m%5===0&&m%p!==0&&m%4===3,"family parameters");
 chk(order(3,11)===5&&mod(-4n*inv(3n,11n),11n)===inv(2n,11n),"root factorization");
 const scans=full?[7,11,13,19,23,29,31].map(p=>[p,scan(p,250000,false)]):[];
 if(full){
   chk(scans.reduce((s,[,a])=>s+a.length,0)===4,"deep seeds");
   chk(scans.every(([,a])=>a.every(t=>!Number.isInteger(Math.sqrt(t.m)))),"no deep square roots in scope");
 }
 return {controls,scans};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(process.argv.includes("--scan")),null,2));
