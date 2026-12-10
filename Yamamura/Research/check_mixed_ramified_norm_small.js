
const check=(v,s)=>{if(!v)throw Error(s);};
const g=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const abs=x=>x<0n?-x:x;
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const div=(a,b)=>{
 const r=a.slice(),q=Array(Math.max(0,a.length-b.length+1)).fill(0n);
 while(r.length>=b.length){
  const j=r.length-b.length,v=r.at(-1);q[j]=v;
  for(let k=0;k<b.length;k++)r[k+j]-=v*b[k];
  trim(r);
 }
 return [trim(q),r];
};
const cache=new Map([[1,[-1n,1n]]]);
const cyclo=d=>{
 if(cache.has(d))return cache.get(d);
 let p=Array(d+1).fill(0n);p[0]=-1n;p[d]=1n;
 for(let i=1;i<d;i++)if(d%i===0){const[q,r]=div(p,cyclo(i));check(r.length===0,"cyclotomic exact quotient");p=q;}
 cache.set(d,p);return p;
};
const bareiss=A=>{
 const d=A.length;let z=1n,s=1n;
 for(let i=0;i+1<d;i++){
  let j=i;while(j<d&&!A[j][i])j++;if(j===d)return 0n;
  if(j!==i){[A[j],A[i]]=[A[i],A[j]];s=-s;}
  for(let k=i+1;k<d;k++)for(let l=i+1;l<d;l++){
   const x=A[i][i]*A[k][l]-A[k][i]*A[i][l];check(x%z===0n,"Bareiss exact");A[k][l]=x/z;
  }
  z=A[i][i];
 }
 return s*A[d-1][d-1];
};
const Dnorm=(n,d)=>{
 let D=1n;for(let k=1n;k<=BigInt(n);k++)D=D/g(D,k)*k;
 const H=Array(d).fill(0n);H[0]=D;for(let k=1;k<=n;k++)H[k%d]+=D/BigInt(k);
 const P=cyclo(d),r=div(trim(H),P)[1],k=P.length-1,A=Array.from({length:k},()=>Array(k).fill(0n));let u=r;
 for(let j=0;j<k;j++){for(let i=0;i<k;i++)A[i][j]=u[i]??0n;u=div([0n,...u],P)[1];}
 return bareiss(A);
};
const out=[];
for(const[n,d,qs]of [[21,21,[3,7]],[63,21,[3,7]],[63,63,[3,7]],[147,21,[3,7]],[147,147,[3,7]],[55,55,[5,11]],[165,55,[5,11]]]){
 const R=Dnorm(n,d);check(R>0n,"positive actual norm");
 for(const p0 of qs){const p=BigInt(p0);let t=R,v=0;while(t%p===0n){t/=p;v++;}
 let b=1n,k=(p-1n)/2n,u=t%p;while(k){if(k&1n)b=b*u%p;u=u*u%p;k>>=1n;}
 check(b===1n,"mixed ramified angular square");
 out.push({n,d,p:p0,v,unit:Number(t%p)});
 }
}
console.log(out);
