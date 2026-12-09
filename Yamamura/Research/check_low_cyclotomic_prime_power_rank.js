"use strict";
function assert(b,m){if(!b)throw Error(m)}
const gcd=(a,b)=>b?gcd(b,a%b):a;
const mod=(x,p)=>((x%p)+p)%p;
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function pow(a,b,p){let v=1;while(b){if(b%2)v=mod(v*a,p);b=Math.floor(b/2);if(b)a=mod(a*a,p)}return v}
function isqrt(a){if(a<2n)return a;let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));while(true){const y=(x+a/x)>>1n;if(y>=x)return x;x=y}}
function seed(q,a){const Q=BigInt(q);return ((1n<<Q**BigInt(a))+1n)/((1n<<Q**BigInt(a-1))+1n)}
function phi(q,a){const d=q**a,e=d/q, f=Array(d-e+1).fill(0);for(let j=0;j<q;j++)f[j*e]=1;return f}
function trim(A){while(A.length&&!A[A.length-1])A.pop();return A}
function rem(A,B,p){A=A.slice();const inv=pow(B[B.length-1],p-2,p);for(let i=A.length-B.length;i>=0;i--){
 const m=mod(A[B.length-1+i]*inv,p);if(m)for(let j=0;j<B.length;j++)A[i+j]=mod(A[i+j]-m*B[j],p);
}return trim(A)}
function resultant(A,B,p){let ans=1;while(B.length>1){const m=A.length-1,n=B.length-1, C=rem(A,B,p);if(!C.length)return 0;
 if((m*n)%2)ans=-ans;
 ans=mod(ans*pow(B[n],m-C.length+1,p),p);
 [A,B]=[B,C];
}return B.length?mod(ans*pow(B[0],A.length-1,p),p):0}
function actual(n,p,q,a){
 const d=q**a,Z=Array(d).fill(0);
 for(let k=1;k<=n;k++)if(k%p===0)Z[k%d]=mod(Z[k%d]+pow(k/p,p-2,p),p);
 return resultant(phi(q,a),trim(Z),p);
}
function exact(n,T){
 const h=T.map(([q,a])=>[q,a,seed(q,a)]);
 const basis=Array(h.length).fill(0);let rank=0,rows=[],checks=0;
 for(let p=Math.floor(n/3)+1;p<n/2&&rank<h.length;p++)if(prime(p)){
 const signs=[];
 for(const [q,a,v] of h){const P=BigInt(p),v1=Number(v%P),V=actual(n,p,q,a);
  const W=mod(v1*pow(pow(2,phi(q,a).length-1,p),p-2,p),p);
  checks++;assert(V===W,"independent polynomial resultant: "+[n,p,q,a,V,W]);
  signs.push(V===0?0:pow(V,(p-1)/2,p)===1?1:-1);
 }
 if(signs.includes(0))continue;
 let mask=signs.reduce((z,c,i)=>z|(c<0?1<<i:0),0);
 for(let i=basis.length-1;i>=0;i--)if((mask>>i)&1){
  if(basis[i])mask^=basis[i];else{basis[i]=mask;rank++;rows.push([p,signs]);break}
 }
 }
 assert(rank===h.length,"full independent rank");
 return {rows,checks};
}
function replay(){
 const h=[];for(let q=3;q<=67;q+=2)if(prime(q))for(let a=1;q**a<=47000;a++){
  const N=seed(q,a),S=q===3?N/3n:N;
  assert((q!==3||N%3n===0n&&S%3n!==0n)&&((a!==1||q===3)||N%8n===3n),"seed divisibility");
  if(q!==3||a!==1){const v=isqrt(S);assert(v*v<S&&(v+1n)*(v+1n)>S,"private nonsquare");h.push(S)}
 }
 let pairs=0;for(let i=0;i<h.length;i++)for(let j=0;j<i;j++){assert(gcd(h[i],h[j])===1n,"private gcd");pairs++}
 const n=99225,T=[[3,1],[5,1],[7,1],[3,2],[5,2],[3,3],[7,2],[3,4]];
 const {rows,checks}=exact(n,T);assert(2*n>=3*65536&&4*n<7*65536&&T.every(([q,a])=>n%q**a===0),'hard-quarter scope');
 return {seeds:h.length,pairs,n,checks,conductors:T.map(([q,a])=>q**a),rows};
}
console.log(JSON.stringify(replay(),null,2));
