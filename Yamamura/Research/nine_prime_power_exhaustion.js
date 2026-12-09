// Exact replay, no external dependencies. Node >=18.
// Run: node Yamamura/Research/nine_prime_power_exhaustion.js
const assert = require("node:assert/strict");
function mod(a,p){return (a%p+p)%p;}
function pow(a,e,p){let r=1n;a=mod(a,p);while(e){if(e&1n)r=r*a%p;a=a*a%p;e>>=1n;}return r;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function prime(p){if(p<2n)return false;if(p%2n===0n)return p===2n;for(let d=3n;d*d<=p;d+=2n)if(p%d===0n)return false;return true;}
function det(A){A=A.map(r=>r.slice());let prev=1n,sign=1n;for(let k=0;k<A.length-1;k++){let j=k;while(j<A.length&&A[j][k]===0n)j++;if(j===A.length)return 0n;if(j!==k){[A[k],A[j]]=[A[j],A[k]];sign=-sign;}let pivot=A[k][k];for(let i=k+1;i<A.length;i++)for(let j=k+1;j<A.length;j++){let t=pivot*A[i][j]-A[i][k]*A[k][j];assert.equal(t%prev,0n);A[i][j]=t/prev;}for(let i=k+1;i<A.length;i++)A[i][k]=0n;prev=pivot;}return sign*A.at(-1).at(-1);}
const L=2520n, coeff=Array(9).fill(0n);for(let i=1;i<=9;i++)coeff[i%9]=L/BigInt(i);
assert.equal(coeff.reduce((a,b)=>a+b),7129n);
const mat=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>coeff[(i-j+9)%9]-coeff[(8-j+9)%9]));
const Q=98481394090065580021n, N=37n*229n*367n*Q,D=L**8n;
assert.equal(det(mat),N);
const fs=[2n,3n,5n,7n,1049n,8278766717447n];
assert.equal(Q-1n,2n**2n*3n**4n*5n*7n*1049n*8278766717447n);
for(const r of fs)assert(prime(r));
let base=2n;while(!(pow(base,Q-1n,Q)===1n&&fs.every(r=>gcd(pow(base,(Q-1n)/r,Q)-1n,Q)===1n)))base++;
for(const p of [37n,229n,367n,7129n])assert(prime(p));
const data=[[37n,11n,1n],[229n,82n,1n],[367n,336n,-1n],[Q,41632135736592910782n,-1n],[7129n,2860n,-1n]];
for(const [p,u,chi] of data){const t=N%p===0n?N/p:N;assert(t%p!==0n);assert.equal(mod(t*pow(D,p-2n,p),p),u);assert.equal(pow(u,(p-1n)/2n,p),mod(chi,p));}
assert.equal(7129n%7129n,0n);assert.equal(2520n+1n,2521n);
const rows=[[5n,1n,23n],[5n,3n,563n],[5n,5n,14083n],[5n,7n,351563n],[5n,9n,8789113n],[5n,11n,219726587n],[5n,13n,5493164153n],[37n,1n,167n],[37n,3n,227951n],[37n,5n,312047807n],[229n,1n,1031n],[229n,3n,54040453n]];
const bound=16000000000n;
for(const [q,a,p] of rows){const n=9n*q**a;assert(n<bound);assert(prime(p));assert(p<=n&&n<2n*p);assert.equal(pow(n,(p-1n)/2n,p),p-1n);}
for(const q of [5n,37n,229n]){let a=1n;while(9n*q**a<bound){assert(rows.some(r=>r[0]===q&&r[1]===a));a+=2n;}assert(9n*q**a>=bound);}
const n=9n*Q,b=11n**20n;assert(b<=n&&n<2n*b);assert.equal(pow(n,5n,11n),10n);
// Conservative analytic inequality: log(8e9)>22 since e<11/4 and (11/4)^22<8e9.
assert(11n**22n<8000000000n*4n**22n);assert(3n*6000n<840n*22n);
console.log("PASS: exact 8x8 norm, harmonic numerator, Lucas base "+base+", 5 local units, 12 finite first-band witnesses, Q exponent-one witness, explicit analytic threshold inequalities.");
