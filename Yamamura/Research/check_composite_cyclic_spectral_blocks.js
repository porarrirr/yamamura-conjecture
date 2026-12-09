// Exact finite-field and F2 cyclic-operator replay; no giant resultants.
function main(){
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 function pow(a,b,p){let z=1n;a=(BigInt(a)%p+p)%p;b=BigInt(b);for(;b;b>>=1n,a=a*a%p)if(b&1n)z=z*a%p;return z}
 function prime(n){if(n<2n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true}
 function deg(a){return a.toString(2).length-1}
 function div(a,b){let q=0n;while(a&&deg(a)>=deg(b)){let j=BigInt(deg(a)-deg(b));q^=1n<<j;a^=b<<j}return [q,a]}
 function gcd(a,b){while(b)[a,b]=[b,div(a,b)[1]];return a}
 function mul(a,b){let q=0n;for(;b;b>>=1n,a<<=1n)if(b&1n)q^=a;return q}
 function vp2(k){return k&(-k)}
 let products=0,rects=0;
 for(const [p0,r0,g] of [[11,5,2],[43,7,3],[2731,13,2],[43691,17,3]]){
  const p=BigInt(p0),r=BigInt(r0),B=r0-1;assert(prime(p)&&prime(r)&&p%4n===3n,"prime");
  assert(pow(-2,r,p)===1n&&p!==3n,"order");const residues=Array.from({length:B},(_,j)=>Number(pow(g,j,r)));
  assert(new Set(residues).size===B,"generator");
  let f=residues.map(u=>{let v=(pow(-2,u,p)-1n)*pow(-3,p-2n,p)%p;assert(v!==0n,"unit");return Number(pow(v,(p-1n)/2n,p)===p-1n)});
  let F=f.reduce((z,v,j)=>z^(BigInt(v)<<BigInt(j)),0n),Q=(1n<<BigInt(B))^1n,A=div(Q,gcd(F,Q))[0];
  let M=vp2(B)/2,m=B/(2*M);
  let known=1n;for(let j=0;j<M+1;j++)known=mul(known,3n);
  if(m===3)for(let j=0;j<M;j++)known=mul(known,7n);
  assert(A===known,"annihilator "+p0+" "+A);
  let shift=(a,k)=>a.map((v,j)=>v^a[(j-k+B)%B]);
  for(let j=0;j<B;j++)assert((f[j]^f[(j+B/2)%B])===1,"antipodal");
  function walk(a,ks,depth){
    let W=ks.reduce((v,k)=>v+vp2(k),0),W3=ks.filter(k=>k%3===0).reduce((v,k)=>v+vp2(k),0);
    let extra=m===1||W3>=M;
    assert(a.every(x=>x===0)===(W>=M+1&&extra),"zero");
    assert(a.every(x=>x===1)===(W===M&&extra),"one");products++;
    if(depth)for(let k=1;k<B;k++)walk(shift(a,k),[...ks,k],depth-1);
  }
  walk(f,[],4);
  for(let k=0;k<B;k++)for(let l=0;l<B;l++)for(let u=1;u<=4;u++)for(let v=1;v<=4;v++){
   let s=0,a=shift(shift(f,k),l);
   for(let i=1;i<=u;i++)for(let j=1;j<=v;j++)s^=a[(i*k+j*l)%B];
   let z=shift(shift(f,u*k%B),v*l%B)[(u*k+v*l)%B];
   assert(s===z,"rectangle");rects++;
  }
  if(r0===13){
   for(const [ell,expectedBits,expectedTotal] of [[75679n,"11111110",1],[75703n,"10111101",0]]){
    assert(prime(ell),"ell");let n=(3n*ell)**2n;
    assert(2n*p**3n<=n&&n<3n*p**3n&&6n*2n**35n<=4n*n&&4n*n<7n*2n**35n,"band/quarter");
    let k=residues.indexOf(3),l=residues.indexOf(Number(ell%r)),bits=[];
    for(let i=0;i<3;i++)for(let j=0;j<3;j++){if(i+j===0)continue;let a=f;if(i)a=shift(a,k);if(j)a=shift(a,l);bits.push(a[(i*k+j*l)%B])}
    let total=bits.reduce((x,y)=>x^y,0);
    assert(bits.join("")===expectedBits&&total===expectedTotal,"row "+bits.join(""));
    assert(total===f[residues.indexOf(Number(n%r))],"total");assert((bits[0]^bits[1])===1||total===1,"negative pure block");
   }
  }
 }
 return {products,rectangles:rects,actual_character_rows:2};
}
console.log(JSON.stringify(main()));
