"use strict";
const mod=(x,m)=>((x%m)+m)%m;
function inv(x,m){let a=m,b=mod(x,m),s=0,t=1;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[s,t]=[t,s-q*t];}if(a!==1)throw Error("nonunit");return mod(s,m);}
function trim(f){while(f.length&&!f.at(-1))f.pop();return f;}
function divrem(f,g,m){if(!g.length)throw Error("zero divisor polynomial");let a=f.slice(),c=Array(Math.max(0,f.length-g.length+1)).fill(0);const u=inv(g.at(-1),m);
 for(let i=a.length-1;i>=g.length-1;i--){const y=a[i]*u%m,k=i-g.length+1;c[k]=y;if(y)for(let j=0;j<g.length;j++)a[k+j]=mod(a[k+j]-y*g[j],m);}
 return [trim(c),trim(a)];}
function power(a,e,p){let y=1;while(e){if(e%2)y=y*a%p;a=a*a%p;e=Math.floor(e/2);}return y;}
function res(a,b,p){let u=1;for(;;){if(!b.length)return 0;const d=a.length-1,e=b.length-1;
 if(!e)return u*power(b[0],d,p)%p;
 const [,r]=divrem(a,b,p);if(!r.length)return 0;
 u=mod(((d*e)%2?-1:1)*u*power(b.at(-1),d-r.length+1,p),p);a=b;b=r;}}
// Standalone extension of the arithmetic in the pinned #11 checker.
function monicGCD(a,b,p){while(b.length){const [,r]=divrem(a,b,p);a=b;b=r;}const u=inv(a.at(-1),p);return a.map(x=>x*u%p);}
function scaled(n,p,q,m){const A=[q%m];for(let i=1;i<=n;i++){let t=i,u=q;while(t%p===0){t/=p;u/=p;}A.push(u*inv(t,m)%m);}return A;}
function canBeSingular(n,p){
 let q=1;while(q*p<=n)q*=p;
 if(q===1)return true; // no need to accelerate the small unscaled cases
 const H=[0];for(let j=1;j<=Math.floor(n/q);j++)H.push(inv(j,p));
 const reduce=f=>divrem(f,H,p)[1];
 function mulmod(a,b){if(!a.length||!b.length)return [];
   const f=Array(a.length+b.length-1).fill(0);
   for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)f[i+j]=(f[i+j]+a[i]*b[j])%p;
   return reduce(trim(f));}
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>((a[i]||0)+(b[i]||0))%p));
 const x=reduce([0,1]);
 function geo(k){if(!k)return [[1],[]];const [v,g]=geo(Math.floor(k/2)),w=mulmod(v,v),j=add(g,mulmod(v,g));
   return k%2?[mulmod(w,x),add(j,w)]:[w,j];}
 return monicGCD(H,geo(n)[1],p).length>1;
}
function census(n,p){
 if(p<3||n%p===0)throw Error("odd p not dividing n required");let q=1,e=0;while(q*p<=n){q*=p;e++;}
 const G=Array(n).fill(1), m=p**(e+2), A=scaled(n,p,q,m);
 let D=monicGCD(G,trim(A.map(x=>x%p)),p), counts=[n-D.length], lower=D.length-1;
 for(let j=1,z=p;j<=e+1&&D.length>1;j++,z*=p){
   const [,B]=divrem(A.map(x=>x%(p*z)),D,p*z);
   if(B.some(x=>x%z))throw Error("divisibility at digit "+j);
   const E=monicGCD(D,trim(B.map(x=>x/z)),p);
   counts.push(D.length-E.length);D=E;lower+=D.length-1;
 }
 return {e,counts,lower,unresolved:D.length-1};
}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function exactNorm(n){
 let l=1n;for(let i=1n;i<=BigInt(n);i++)l=l/gcd(i,l)*i;
 const v=Array(n).fill(0n);v[0]=l+l/BigInt(n);for(let i=1;i<n;i++)v[i]=l/BigInt(i);
 const M=Array.from({length:n-1},(_,i)=>Array.from({length:n-1},(_,j)=>v[(i-j+n)%n]-v[(n-1-j+n)%n]));
 let prev=1n,sg=1n;
 for(let i=0;i<n-2;i++){let j=i;while(j<n-1&&!M[j][i])j++;if(j===n-1)return [0n,l];if(i!==j){[M[i],M[j]]=[M[j],M[i]];sg=-sg;}
  const z=M[i][i];for(let j=i+1;j<n-1;j++)for(let k=i+1;k<n-1;k++){const b=M[j][k]*z-M[j][i]*M[i][k];if(b%prev)throw Error("Bareiss");M[j][k]=b/prev;}prev=z;
 }
 return [sg*M[n-2][n-2],l];}
function run(hi=1997){
 if(!Number.isSafeInteger(hi)||hi<5||hi>2000)throw Error("n must be 5..2000");
 const ps=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73];
 let checked=0,truncated=0,resolvedDeep=0;const controls=[];
 for(let n=2;n<=45;n++){const [N,l]=exactNorm(n);
   if(!N)throw Error("zero exact norm");
   for(const p of ps.filter(p=>n%p!==0)){
     let d=N,v=0;const P=BigInt(p);while(d%P===0n){d/=P;v++;}
     const z=census(n,p);
     if(v<z.lower||(!z.unresolved&&v!==z.lower))throw Error("norm mismatch "+n+","+p);
     if((z.counts[0]!==n-1)!==canBeSingular(n,p)&&p<=n)throw Error('prefilter');
     if(z.unresolved){truncated++;if(controls.length<6)controls.push({n,p,v,...z});}
     if(!z.unresolved&&z.counts.slice(2).some(Boolean))resolvedDeep++;checked++;
   }
 }
 const gains=[],singular=[],mixed=[], rescues=[];
 for(let n=5;n<=hi;n+=4)for(const p of ps){if(n%p===0||!canBeSingular(n,p))continue;
   const z=census(n,p);
   if(z.unresolved){if(singular.length<8)singular.push([n,p,z.lower,z.unresolved]);continue;}
   if(z.counts.slice(2).some(Boolean)){
     rescues.push([n,p,z.counts,z.lower]);
     if(z.lower%2)gains.push([n,p,z.counts,z.lower]);
     if(z.counts.slice(1).filter(Boolean).length>1)mixed.push([n,p,z.counts,z.lower]);
   }
 }
 return {hi,checked,truncated,resolvedDeep,controls,additionalOddWitnesses:gains.length,gains:gains.slice(0,16),
 resolvedBeyondP2:rescues.length, examplesBeyondP2:rescues.slice(0,16), mixed:mixed.slice(0,10),unresolvedExamples:singular};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]??1997))));
