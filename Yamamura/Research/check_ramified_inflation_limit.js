// Standalone exact modular coefficient checker; Node.js.
function check(){
  const mod=(a,m)=>(a%m+m)%m;
  function inv(a,m){let b=m,x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y];}if(a!==1n)throw Error("nonunit");return mod(x,m);}
  function coeff(m,p,r,K){
    let e=0;while(p**(e+1)<=m)e++;
    const P=BigInt(p), M=P**BigInt(K),N=m*p**r;
    const ip=Number(inv(BigInt(p)**BigInt(r)%BigInt(m),BigInt(m)));
    let h=Array(m).fill(0n);
    for(let k=1;k<=N;k++){let t=k,v=0;while(t%p===0){t/=p;v++;}
      let i=(k*ip)%m;
      h[i]=mod(h[i]+P**BigInt(e+r-v)*inv(BigInt(t)%M,M),M);
    }return h;
  }
  function require(ok,msg){if(!ok)throw Error(msg);}
  let comparisons=0,half=0,transitions=0;
  for(const [m,p,max] of [[9,5,4],[9,7,3],[25,11,2],[49,5,3],[81,7,2],[21,5,3],[9,37,2],[25,3,4]]){
    let e=0;while(p**(e+1)<=m)e++;
    for(let r=0;r<max;r++){
      let K=e+2*r+2,M=BigInt(p)**BigInt(K);
      let a=coeff(m,p,r,K),b=coeff(m,p,r+1,K);
      for(let i=0;i<m;i++){require(mod(a[i]-b[i],M)===0n,`step ${m} ${p} ${r} ${i}`);comparisons++;}
    }
    for(let r=2;r<=max;r+=2){
      let K=e+r+2,M=BigInt(p)**BigInt(K);
      let a=coeff(m,p,r/2,K),b=coeff(m,p,r,K);
      for(let i=0;i<m;i++){require(mod(a[i]-b[i],M)===0n,"half-depth");half++;}
    }
  }
  // Arithmetic of the cutoffs in #293 away from the transition w=e+r.
  for(let e=0;e<6;e++)for(let r=2;r<=28;r+=2)for(let w=0;w<60;w++){
    if(w===e+r)continue;
    let v=Math.min(w,e+r);
    let J1=Math.min(r,Math.max(0,Math.floor((v-e)/2)));
    let Jn=Math.min(r,Math.max(0,Math.floor((v-e-1)/2)));
    require(J1===(w<e+r?Math.max(0,Math.floor((w-e)/2)):r/2),"identity");
    require(Jn===(w<e+r?Math.max(0,Math.floor((w-e-1)/2)):r/2-1),"nonidentity");
    transitions++;
  }
  return {comparisons,half,transitions};
}
console.log(check());
