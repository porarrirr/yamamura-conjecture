"use strict";
function check(ok, msg) { if (!ok) throw Error(msg); }
function H(n) { let s=0;for(let k=1;k<=n;k++)s+=1/k;return s; }
function direct(n,d) {
  let s=0;
  for(let j=0;j<d;j++){
    let a=1,b=0,t=2*Math.PI*j/d;
    for(let k=1;k<=n;k++){a+=Math.cos(k*t)/k;b+=Math.sin(k*t)/k;}
    s+=Math.log(Math.hypot(a,b));
  }
  return s;
}
function negRoot(n) {
  // B_n(-r) from its explicit expression; used only for small n.
  function f(r) {
    let p=1,s=0;for(let k=1;k<=n;k++){p*=-r;s+=p/k;}
    return 1-(1-1/p)*Math.log1p(r)+s/p;
  }
  let a=1,b=4;
  check(f(a)>0&&f(b)<0,"negative real root bracket");
  for(let i=0;i<50;i++){const m=(a+b)/2;if(f(m)>0)a=m;else b=m;}
  return (a+b)/2;
}
function integral(n,d,N=4096) {
  const h=n/d, harmonic=H(n);
  function f(v) {
    if(v===0)return h/(1+harmonic);
    const u=h*v,w=Math.exp(-u),s=-Math.expm1(-u);
    let a=1-s*Math.log(Math.expm1(u/n));
    for(let k=1;k<=n;k++)a+=Math.exp(-u*(1-k/n))/k;
    return Math.atan2(Math.PI*s,a)/(Math.PI*Math.expm1(v));
  }
  const g=t=>2*t*f(t*t);
  let t=g(0)+g(6), step=6/N;
  for(let i=1;i<N;i++) t+=(i%2?4:2)*g(i*step);
  return t*step/3;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function exact(n,d){
  let L=1n;for(let k=1n;k<=BigInt(n);k++)L=L*k/gcd(L,k);
  const c=Array(d).fill(0n);c[0]=L;
  for(let k=1;k<=n;k++) c[k%d]+=L/BigInt(k);
  const M=Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>c[(i-j+d)%d]));
  let g=1n,sign=1n;
  for(let k=0;k<d-1;k++){
    let row=k;while(row<d&&M[row][k]===0n)row++;
    if(row===d)return [0n,L**BigInt(d)];
    if(row!==k){[M[k],M[row]]=[M[row],M[k]];sign=-sign;}
    for(let i=k+1;i<d;i++)for(let j=k+1;j<d;j++){
      const v=M[i][j]*M[k][k]-M[i][k]*M[k][j];
      check(v%g===0n,"Bareiss division");M[i][j]=v/g;
    }
    g=M[k][k];
  }
  return [sign*M[d-1][d-1],L**BigInt(d)];
}
function fftFullLog(n){
  const re=new Float64Array(n),im=new Float64Array(n);
  for(let i=0,j=0;i<n;i++){
    re[j]=i===0?1+1/n:1/i;
    let bit=n>>1;
    while(bit&&(j&bit)){j^=bit;bit>>=1;} j^=bit;
  }
  for(let m=2;m<=n;m*=2){
    const roots=Array.from({length:m/2},(_,k)=>[Math.cos(2*Math.PI*k/m),Math.sin(2*Math.PI*k/m)]);
    for(let j=0;j<n;j+=m)for(let k=0;k<m/2;k++){
      const [c,s]=roots[k],i=j+k,l=i+m/2,r=c*re[l]-s*im[l],t=s*re[l]+c*im[l];
      re[l]=re[i]-r;im[l]=im[i]-t;re[i]+=r;im[i]+=t;
    }
  }
  let a=0,err=0;
  for(let j=0;j<n;j++){const y=Math.log(Math.hypot(re[j],im[j]))-err,t=a+y;err=t-a-y;a=t;}
  return a;
}
function run(){
  let fine=0,exactChecks=0,maxError=0;
  for(const n of [1,2,3,4,5,6,8,9,10,12,15,16,21,25,27,32,45,49,63,81,125,243,343])
    for(const d of [1,2,3,4,5,7,8,9,13,n].filter((d,i,a)=>n%d===0&&a.indexOf(d)===i)){
      const root=negRoot(n),v=direct(n,d);
      const w=Math.log1p(-Math.pow(-1/root,d))+integral(n,d);
      maxError=Math.max(maxError,Math.abs(v-w));
      check(Math.abs(v-w)<3e-7,"integral root-filter check "+[n,d,v,w]);fine++;
      if(d<=13){
        const [P,Q]=exact(n,d),shift=BigInt(Math.max(0,Q.toString(2).length-100));
        check(Math.abs(Math.log(Number(P>>shift)/Number(Q>>shift))-v)<1e-10,"exact resultant");exactChecks++;
      }
    }
  const fftControls=[8,16,32,64,128];
  for(const n of fftControls)check(Math.abs(fftFullLog(n)-direct(n,n))<1e-10,"FFT direct");
  const asym=[8,10,12,14,16,18].map(k=>{
    const n=2**k,L=Math.log(n),logP=fftFullLog(n),h=H(n);
    return {n,LlogP:L*logP,scaledGap:L*L*(-Math.expm1(Math.log1p(-1/(1+h))+logP))};
  });
  const towers=[];
  for(const q of [3,5,7])for(let n=q;n<=800;n*=q)
    towers.push({q,n,scaled:Math.log(n)*(direct(n,n)-direct(n,n/q)),limit:1-H(q)});
  return {fine,exactChecks,maxError,fftControls:fftControls.length,asym,towers};
}
if(typeof module!=="undefined" && require.main===module)console.log(JSON.stringify(run(),null,2));
