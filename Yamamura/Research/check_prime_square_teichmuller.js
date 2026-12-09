// Exact BigInt checker. Run: node Yamamura/Research/check_prime_square_teichmuller.js
const assert = (b,m) => { if(!b) throw Error(m); };
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b];}return a<0n?-a:a;};
const mod=(a,m)=>((a%m)+m)%m;
const pow=(a,k,m)=>{let r=1n;a=mod(a,m);while(k){if(k&1n)r=r*a%m;a=a*a%m;k>>=1n;}return r;};
function smallPrime(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true;}
const cert=new Map([
[24050371891816688236678350611883781n,[6n,[[2n,2],[3n,1],[5n,1],[9923n,1],[8335057n,1],[4846396924644504038933n,1]]]],
[8335057n,[5n,[[2n,4],[3n,1],[173647n,1]]]],
[173647n,[3n,[[2n,1],[3n,2],[11n,1],[877n,1]]]],
[4846396924644504038933n,[2n,[[2n,2],[71n,1],[107n,1],[373n,1],[427570792605493n,1]]]],
[427570792605493n,[5n,[[2n,2],[3n,1],[37n,1],[962997280643n,1]]]],
[962997280643n,[2n,[[2n,1],[238171n,1],[2021651n,1]]]],
[238171n,[10n,[[2n,1],[3n,1],[5n,1],[17n,1],[467n,1]]]],
[2021651n,[7n,[[2n,1],[5n,2],[40433n,1]]]],
[40433n,[5n,[[2n,4],[7n,1],[19n,2]]]]
]);
function prime(p){if(p<10000n)return smallPrime(p);const c=cert.get(p);if(!c)return smallPrime(p);
 const [a,f]=c;let m=1n;for(const [r,e] of f){assert(prime(r),"factor primality");m*=r**BigInt(e);assert(gcd(pow(a,(p-1n)/r,p)-1n,p)===1n,"Lucas gcd");}
 assert(m===p-1n && pow(a,p-1n,p)===1n,"Lucas certificate");return true;}
function norm(q, modulus=0n){
 const n=q*q;let L=1n;for(let j=1;j<=n;j++){let z=BigInt(j);L=L/gcd(L,z)*z;}
 const a=Array(q).fill(0n);a[0]=L;for(let j=1;j<=n;j++)a[j%q]+=L/BigInt(j);
 const A=Array.from({length:q-1},(_,i)=>Array.from({length:q-1},(_,j)=>{
 let z=a[(i-j+q)%q]-a[(q-1-j+q)%q];return modulus?mod(z,modulus):z;}));
 let prev=1n,sign=1n;
 for(let k=0;k<q-2;k++){let t=k;while(t<q-1&&A[t][k]===0n)t++;if(t===q-1)return [0n,L];
 if(t!==k){[A[t],A[k]]=[A[k],A[t]];sign=-sign;}
 const pivot=A[k][k];for(let i=k+1;i<q-1;i++){for(let j=k+1;j<q-1;j++){const v=A[i][j]*pivot-A[i][k]*A[k][j];assert(v%prev===0n,"Bareiss");A[i][j]=v/prev;}A[i][k]=0n;}prev=pivot;}
 const R=sign*A[q-2][q-2];return [modulus?mod(R,modulus):R,L];}
const Q=(q,a)=>{assert(a%q!==0n,"unit");return (pow(a,q-1n,q*q)-1n)/q;};
for(const [q,p] of [[5,11n],[7,88725463n],[29,9281n]]){
 assert(prime(BigInt(q))&&prime(p),"primes");
 const n=q*q,k=2**Math.floor(Math.log2(n));assert(3*k<=2*n&&4*n<7*k,"quarter");
 const [r]=norm(q,p*p);assert(r%p===0n&&r!==0n,"valuation exactly one");
 assert(Q(BigInt(q),p)!==0n,"nonlifting prime");
}
const P=24050371891816688236678350611883781n;
assert(prime(P)&&prime(11n)&&prime(31n)&&prime(751n),"complete factorization primes");
const [r,L]=norm(5);const K=11n*751n*P;
assert(r===31n**2n*K,"factorization");
assert(pow(K,4n,25n)===11n&&Q(5n,K)===2n,"aggregate obstruction");
for(const q of [3,5,7,11,13,17,19,29]){
 const Qq=BigInt(q),[R,C0]=norm(q,Qq*Qq),C=C0/(Qq*Qq);
 assert(R===pow(C,Qq-1n,Qq*Qq),"local lower norm normalization");
}
assert(Q(5n,11n)!==0n&&Q(5n,41n)!==0n&&Q(5n,11n*41n)===0n,"aggregate cancellation control");
console.log("PASS: 3 private valuation controls, Lucas-certified aggregate example, 8 normalization congruences, one cancellation control");
