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
function replay(){
 const f=[];let below=0;
 for(let D=3;D<=7000;D+=2){const v=val(D);if(!v.mixed||v.k<v.bound||!v.noBad)continue;const z=seed(v),x=isqrt(z);
 assert(x*x<z&&(x+1n)*(x+1n)>z,"gap");if(v.k<v.r)below++;f.push(z);}
 let gcds=0,g=1n;for(const z of f){assert(gcd(g%z,z)===1n,"private");g*=z;gcds++;}
 const n=99225,ds=[3,5,7,9,25,27,49,81,6615],vs=ds.map(val),A=vs.map(cp),E=vs.map(seed),rows=[],basis=Array(ds.length).fill(0);
 assert(ds.every(d=>n%d===0)&&2*n>=3*65536&&4*n<7*65536,"scope");
 let checks=0;
 for(let p=33076;p<n/2&&rows.length<ds.length;p++)if(prime(p)){
 let mask=0,okay=true;
 for(let i=0;i<ds.length;i++){const a=resultant(A[i],[0,1,pow(2,p-2,p)],p),b=mod(Number(E[i]%BigInt(p))*pow(pow(2,vs[i].phi,p),p-2,p),p);
 assert(a===b,"resultant");checks++;if(a===0)okay=false;else if(pow(a,(p-1)/2,p)!==1)mask|=1<<i;}
 if(!okay)continue;const input=mask;
 for(let i=ds.length-1;i>=0;i--)if((mask>>i)&1){if(basis[i])mask^=basis[i];else{basis[i]=mask;rows.push([p,input]);break}}
 }
 const v=vs.at(-1);assert(rows.length===ds.length&&v.k<v.r&&v.bound===63,"rank");
 return {mixed:f.length,below,gcds,n,ds,checks,rows};
}
console.log(JSON.stringify(replay(),null,2));
