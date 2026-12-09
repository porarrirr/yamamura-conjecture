/* Exact integer / finite-field replay, no dependencies. */
function replay(){
 const A=(x,m)=>((x%m)+m)%m, ck=(x,msg)=>{if(!x)throw Error(msg)};
 const cases=[[11,2,5,[9],3,57n],[103,3,17,[23,27],3,1815n],[587,5,293,[62,106,410,448],2,1315n],[347,7,173,[19,33,74,114,178,217],2,919n],[9587,6,4793,[1311,2513,5023,7028,9050],5,22043596039n]];
 function pow(a,n,p){let r=1;for(;n>0;n=Math.floor(n/2),a=a*a%p)if(n%2)r=r*a%p;return r}
 const inv=(a,p)=>{ck(a%p!==0,"inverse");return pow(A(a,p),p-2,p)};
 const chi=(a,p)=>{let z=pow(A(a,p),(p-1)/2,p);return z===p-1?-1:z};
 const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
 const geom=(x,n,p)=>A((pow(x,Number(n%BigInt(p-1)),p)-1)*inv(x-1,p),p);
 const norm=(rs,n,p)=>rs.reduce((r,x)=>r*geom(x,n,p)%p,1);
 function conv(a,b,p){let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;return c}
 function det(a,p){let z=1;for(let j=0;j<a.length;j++){let i=j;while(i<a.length&&!a[i][j])i++;if(i===a.length)return 0;if(i!==j){[a[i],a[j]]=[a[j],a[i]];z=A(-z,p)}let v=a[j][j];z=z*v%p;let u=inv(v,p);for(i=j+1;i<a.length;i++){let k=a[i][j]*u%p;for(let h=j;h<a.length;h++)a[i][h]=A(a[i][h]-k*a[j][h],p)}}return z}
 function quotientDet(m,n,p){
  const d=m-1,c=Array.from({length:d},(_,i)=>m*inv(i+1,p)%p);
  const X=v=>{let w=Array(d).fill(0);for(let i=1;i<d;i++)w[i]=v[i-1];for(let i=0;i<d;i++)w[i]=A(w[i]-v[d-1]*c[i],p);return w};
  let v=Array(d).fill(0);v[0]=1;let g=Array(d).fill(0);
  for(let k=0;k<n;k++){g=g.map((a,i)=>(a+v[i])%p);v=X(v)}
  let cols=[];for(let i=0;i<d;i++){cols.push(g);g=X(g)}
  return det(Array.from({length:d},(_,i)=>cols.map(v=>v[i])),p)
 }
 function hard(n){const Q=1n<<BigInt(n.toString(2).length-1);return 3n*Q<=2n*n&&4n*n<7n*Q}
 function band(n,p,m,e){const w=BigInt(p)**BigInt(e);return BigInt(m)*w<=n&&n<BigInt(m+1)*w}
 let records=[],pairChecks=0,detChecks=0;
 for(const [p,m,q,roots,e,s] of cases){
  ck(prime(p)&&prime(q)&&q%4===1&&(p-1)%(2*q)===0,"prime parameters");
  ck(chi(m,p)===-1,"m character");ck(roots.length===m-1&&new Set(roots).size===roots.length&&!roots.includes(1),"roots");
  ck(roots.every(x=>pow(x,2*q,p)===1)&&roots.some(x=>pow(x,q,p)===1),"root orders");
  let product=[1];for(let x of roots)product=conv(product,[A(-x,p),1],p);
  ck(product.every((v,i)=>v===m*inv(i+1,p)%p),"factorization");
  const j=Array.from({length:q-1},(_,i)=>i+1).find(i=>i*i%q===q-1);ck(j,"sqrt -1");
  let signs=[[],[],[]];for(let r=1;r<2*q;r+=2){
   let v=chi(norm(roots,BigInt(r)**2n,p),p);signs[v+1].push(r);
   let t=j*r%q;if(t%2===0)t+=q;
   let w=chi(norm(roots,BigInt(t)**2n,p),p);ck(v===-w,"reflection");pairChecks++;
   ck((v===0)===(r%q===0),"singular iff q divides s")
  }
  ck(signs[0].length===(q-1)/2&&signs[1].length===1&&signs[2].length===(q-1)/2,"count");
  for(let n=1;n<=199;n+=2){ck(quotientDet(m,n,p)===norm(roots,BigInt(n),p),"independent quotient det");detChecks++}
  let n=s*s;ck(s%2n===1n&&band(n,p,m,e)&&hard(n)&&chi(norm(roots,n,p),p)===-1,"hard example");
  records.push({p,m,q,j,negative:signs[0].length,zero:signs[1].length,positive:signs[2].length,negResidue:signs[0][0]%q,posResidue:signs[2][0]%q,hardDegree:String(n),e});
 }
 const exps=[11746,6077,4418,4815,3072],t=40635;
 let lows=[3n*2n**BigInt(t-1)],highs=[7n*2n**BigInt(t-2)];
 for(let i=0;i<cases.length;i++){let [p,m]=cases[i],w=BigInt(p)**BigInt(exps[i]);lows.push(BigInt(m)*w);highs.push(BigInt(m+1)*w)}
 const L=lows.reduce((a,b)=>a>b?a:b),U=highs.reduce((a,b)=>a<b?a:b);
 function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
 const l=isqrt(L-1n)+1n,u=isqrt(U-1n);
 const M=cases.reduce((a,c)=>a*BigInt(c[2]),1n);
 ck(u-l>=2n*M,"overlap full residue period");
 function crt(residues){let a=1n,d=2n;for(let i=0;i<cases.length;i++){let q=cases[i][2],z=residues[i];let k=A((z-Number(a%BigInt(q)))*inv(Number(d%BigInt(q)),q),q);a+=d*BigInt(k);d*=BigInt(q)}return a}
 for(let mask=0;mask<32;mask++){
  const wanted=records.map((r,i)=>mask&(1<<i)?r.negResidue:r.posResidue);
  const r=crt(wanted),period=2n*M,s=l+((r-l)%period+period)%period,n=s*s;
  ck(s<=u&&s%2n===1n&&hard(n),"CRT overlap");
  for(let i=0;i<cases.length;i++){let [p,m,,roots]=cases[i];ck(band(n,p,m,exps[i]),"band");ck(chi(norm(roots,n,p),p)===(mask&(1<<i)?-1:1),"CRT sign")}
 }
 const bad=cases.reduce((a,c)=>a*BigInt((c[2]+1)/2),1n);
 return {records,pairChecks,detChecks,patterns:32,overlapExponents:exps,dyadicExponent:t,lowerBits:L.toString(2).length,rootIntervalBits:(u-l+1n).toString(2).length,modulus:String(M),witnessClasses:String(M-bad),allClasses:String(M)}
}
console.log(JSON.stringify(replay(),null,2));
