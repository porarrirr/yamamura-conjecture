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
function scaled(n,p){const m=p*p;let q=1;while(q*p<=n)q*=p;const A=[q%m];
 for(let i=1;i<=n;i++){let t=i,u=q;while(t%p===0){t/=p;u/=p;}A.push((u%m)*inv(t,m)%m);}
 return A;}
function check(n,p){
 if(n%p===0)throw Error("p divides n");const G=Array(n).fill(1), A=scaled(n,p), F=trim(A.map(x=>x%p));
 let D=G, b=F;while(b.length){const [,r]=divrem(D,b,p);D=b;b=r;}
 const w=inv(D.at(-1),p);D=D.map(x=>x*w%p);
 const k=D.length-1;if(!k)return {k,lead:res(G,F,p)};
 const [,B]=divrem(A,D,p*p);if(B.some(x=>x%p!==0))throw Error("not divisible");
 const C=trim(B.map(x=>x/p)),[E,gerr]=divrem(G,D,p);if(gerr.length)throw Error("invalid gcd");
 return {k,lead:res(D,C,p)*res(E,F,p)%p};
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
function run(limit=401,pmax=73){
 if(!Number.isSafeInteger(limit)||limit<5||limit>2000||!Number.isSafeInteger(pmax)||pmax<37||pmax>257)throw Error("bounds: 5..2000, 37..257");
 const ps=[];for(let p=2;p<=pmax;p++)if(ps.every(q=>q*q>p||p%q))ps.push(p);
 let checks=0,singular=0,deep=0,ex=[];const positive=[],deeper=[];
 for(let n=2;n<=36;n++){const [N,l]=exactNorm(n);for(const p of ps.filter(p=>p<40 && n%p!==0)){
  const z=check(n,p),P=BigInt(p);let q=1n;while(q*P<=n)q*=P;const pow=P**BigInt(z.k);
  if(N%pow!==0n)throw Error("valuation floor "+n+","+p);
  const c=Number((N/pow)%P),L=Number((l/q)%P),pred=mod(z.lead*power(L,n-1,p),p);
  if(mod(c,p)!==pred)throw Error("leading unit "+n+","+p);
  if(z.k)singular++;if(z.k&&!z.lead){deep++;if(ex.length<5)ex.push([n,p,z.k]);}checks++;
 }}
 for(let n=5;n<=limit;n+=4)for(const p of ps){if(n%p===0)continue;const z=check(n,p);
  if(z.k%2&&z.lead)positive.push([n,p,z.k,z.lead]);
  if(z.k&&!z.lead&&deeper.length<8)deeper.push([n,p,z.k]);}
 return {checks,singular,deep,ex,limit,pmax,positivePairs:positive.length,
  distinctDegrees:new Set(positive.map(x=>x[0])).size,examples:positive.slice(0,16),
  higherCancellationControls:deeper,oddSquareDegrees:[...new Set(positive.map(x=>x[0]).filter(n=>Number.isInteger(Math.sqrt(n))))]};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(Number(process.argv[2]??401),Number(process.argv[3]??73))));
