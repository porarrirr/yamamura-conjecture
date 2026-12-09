"use strict";
function assert(b,m){if(!b)throw Error(m)}
const gcd=(a,b)=>b?gcd(b,a%b):a;
const mod=(x,p)=>((x%p)+p)%p;
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function pow(a,b,p){let v=1;while(b){if(b%2)v=mod(v*a,p);b=Math.floor(b/2);if(b)a=mod(a*a,p)}return v}
function isqrt(a){if(a<2n)return a;let x=1n<<BigInt(Math.ceil(a.toString(2).length/2));while(true){const y=(x+a/x)>>1n;if(y>=x)return x;x=y}}
function trim(A){while(A.length&&!A[A.length-1])A.pop();return A}
function rem(A,B,p){A=A.slice();const inv=pow(B[B.length-1],p-2,p);for(let i=A.length-B.length;i>=0;i--){
 const m=mod(A[B.length-1+i]*inv,p);if(m)for(let j=0;j<B.length;j++)A[i+j]=mod(A[i+j]-m*B[j],p);
}return trim(A)}
function resultant(A,B,p){let ans=1;while(B.length>1){const m=A.length-1,n=B.length-1, C=rem(A,B,p);if(!C.length)return 0;
 if((m*n)%2)ans=-ans;
 ans=mod(ans*pow(B[n],m-C.length+1,p),p);
 [A,B]=[B,C];
}return B.length?mod(ans*pow(B[0],A.length-1,p),p):0}

function fac(n){const L=[];for(let p=2;p*p<=n;p++)if(n%p===0){let z=1;while(n%p===0){z*=p;n/=p}L.push([p,z])}if(n>1)L.push([n,n]);return L}
function val(D){const L=fac(D),r=L.reduce((a,[p])=>a*p,1),k=D/r,h=L.reduce((a,[p])=>a*(p-1),1)/2;
 let j=[[1,1]];for(const [p] of L)j=[...j,...j.map(([m,e])=>[m*p,-e])];if(L.length%2)j=j.map(([m,e])=>[m,-e]);
 const [p,P]=L.at(-1);return {D,r,k,j,phi:2*h*k,bound:2*h-h.toString(2).replaceAll("0","").length+2+3*Math.ceil(Math.sqrt(h+1)),noBad:2*D/P>p-1,mixed:L.length>1};}
function seed(v){let a=1n,b=1n;for(const [j,w] of v.j){const z=(1n<<BigInt(j*v.k))+1n;if(w===1)a*=z;else b*=z;}assert(a%b===0n,"seed");return a/b}
function cp(v){const a=Array(v.phi+1).fill(0);a[0]=1;
 for(const [j,e] of v.j){const s=j*v.k;if(e===1){for(let i=v.phi;i>=s;i--)a[i]-=a[i-s];}
 else for(let i=s;i<=v.phi;i++)a[i]+=a[i-s];}assert(a.at(-1)===1,"monic");return a;}

const ds=[3,5,7,9,25,27,49,81,6615],vs=ds.map(val),coeffs=vs.map(cp),seeds=vs.map(seed);
function mask(p){let w=0;for(let j=0;j<ds.length;j++){const z=Number(seeds[j]%BigInt(p));if(z===0)return -1;const a=pow(z,(p-1)/2,p);okCheck(a,p);if(a!==1)w|=1<<j;}return w}
function okCheck(a,p){assert(a===1||a===p-1,"Euler");}
function direct(p,expected){
 let actual=0;
 const H=[0,1,(p+1)/2];
 for(let j=0;j<ds.length;j++){
  const x=resultant(coeffs[j],H,p),y=pow(x,(p-1)/2,p);okCheck(y,p);
  if(y!==1)actual|=1<<j;
 }
 assert(actual===expected,"independent resultant");
}
function census(n){
 const reps=Array(1<<ds.length).fill(0),counts=Array(reps.length).fill(0);let all=0,sing=0,firstAll=0,distinct=0;
 for(let p=Math.floor(n/3)+1;2*p<n;p++)if(prime(p)){
  all++;const a=mask(p);if(a<0){sing++;continue}counts[a]++;if(!reps[a]){reps[a]=p;distinct++;if(distinct===reps.length)firstAll=p;}
 }
 return {n,all,sing,firstAll,distinct,least:Math.min(...counts),most:Math.max(...counts),reps};
}
const x=census(893025),y=census(99225);
assert(x.distinct===512&&x.least>0,"all patterns");
assert(ds.every(d=>x.n%d===0)&&2*x.n>=3*524288&&4*x.n<7*524288,"hard degree");
x.reps.forEach((p,j)=>direct(p,j));delete x.reps;delete y.reps;
console.log(JSON.stringify({x,y,independentResultants:512*9},null,2));
