'use strict';
// Exact BigInt replay; no dependencies.
function replay(){
const mod=(a,m)=>(a%m+m)%m;
function inv(a,m){let b=m,x=1n,y=0n;a=mod(a,m);while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return mod(x,m)}
const tr=a=>{while(a.length&&a[a.length-1]===0n)a.pop();return a};
const red=(a,m)=>tr(a.map(x=>mod(x,m)));
const add=(a,b,m)=>red(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)),m);
const neg=(a,m)=>red(a.map(x=>-x),m);
const sub=(a,b,m)=>add(a,neg(b,m),m);
const scale=(a,c,m)=>red(a.map(x=>x*c),m);
function mul(a,b,m){if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return red(c,m)}
function divrem(a,b,m){a=red(a,m);if(!b.length)throw Error("divide zero");let q=Array(Math.max(0,a.length-b.length+1)).fill(0n),u=inv(b[b.length-1],m);while(a.length>=b.length){let k=a.length-b.length,c=mod(a[a.length-1]*u,m);q[k]=c;for(let i=0;i<b.length;i++)a[i+k]=mod(a[i+k]-c*b[i],m);tr(a)}return [tr(q),a]}
const rem=(a,b,m)=>divrem(a,b,m)[1];
const mm=(a,b,h,m)=>rem(mul(a,b,m),h,m);
function pow(a,n,h,m){let z=rem([1n],h,m);a=rem(a,h,m);while(n){if(n&1n)z=mm(z,a,h,m);a=mm(a,a,h,m);n>>=1n}return z}
function gcd(a,b,p){while(b.length){[a,b]=[b,rem(a,b,p)]}return a.length?scale(a,inv(a[a.length-1],p),p):[]}
function geom(n,h,p){let a=rem([1n],h,p),b=[],x=rem([0n,1n],h,p);for(const bit of n.toString(2)){b=add(b,mm(a,b,h,p),p);a=mm(a,a,h,p);if(bit==="1"){b=add(b,a,p);a=mm(a,x,h,p)}}return b}
function determinant(a,p){let n=a.length,d=1n;for(let i=0;i<n;i++){let j=i;while(j<n&&!a[j][i])j++;if(j===n)return 0n;if(j!==i){[a[i],a[j]]=[a[j],a[i]];d=-d}let v=a[i][i];d=mod(d*v,p);let u=inv(v,p);for(j=i+1;j<n;j++){let c=mod(a[j][i]*u,p);for(let k=i;k<n;k++)a[j][k]=mod(a[j][k]-c*a[i][k],p)}}return mod(d,p)}
function norm(a,h,p){let n=h.length-1;if(!n)return 1n;let rows=Array.from({length:n},()=>Array(n).fill(0n)),v=rem(a,h,p);for(let j=0;j<n;j++){for(let i=0;i<n;i++)rows[i][j]=v[i]||0n;v=mm(v,[0n,1n],h,p)}return determinant(rows,p)}
function scalarPow(a,n,p){let v=1n;while(n){if(n&1n)v=mod(v*a,p);a=mod(a*a,p);n>>=1n}return v}
function teich(h,r,p,k){let M=p**BigInt(k),t=rem([0n,1n],h,M),ri=inv(r,M);for(let i=1;i<k;i*=2){let err=sub(pow(t,r,h,M),[1n],M);t=mm(t,sub([1n],scale(err,ri,M),M),h,M)}if(sub(pow(t,r,h,M),[1n],M).length)throw Error("lift");return t}
function evalB(n,p,e,k,h,t){let M=p**BigInt(k),step=p**BigInt(Math.max(0,e-k+1)),z=pow(t,step,h,M),v=[];for(let j=n/step;j>=1n;j--){let b=j*step,d=0;while(b%p===0n){b/=p;d++}let c=mod(p**BigInt(e-d)*inv(b,M),M);v=mm(add(v,[c],M),z,h,M)}return add(v,[mod(p**BigInt(e),M)],M)}
function filtration(n,p,oddOnly=false){let e=0,q=1n;while(q*p<=n){q*=p;e++}if(!e)return null;let r=n,a=0,P=1n;while(r%p===0n){r/=p;P*=p;a++}let m=n/q,H=[0n];for(let j=1n;j<=m;j++)H.push(mod(m*inv(j,p),p));let h=gcd(H,geom(r,H,p),p),first=h.slice(),Cdeg=r-1n-BigInt(h.length-1),unit=1n,v=0n;
if(oddOnly){let x=rem([0n,1n],h,p),z=x,un=[1n];for(let j=1;j<h.length;j++){z=pow(z,p,h,p);if(j%2){let g=gcd(h,sub(z,x,p),p),d=gcd(un,g,p);un=mul(un,divrem(g,d,p)[0],p)}}h=un}
else{let HH=mul(H,first,p),num=geom(r,HH,p),[quot,left]=divrem(num,first,p);if(left.length)throw Error("complement");unit=mod(scalarPow(inv(m,p),Cdeg,p)*norm(quot,H,p)*((Cdeg*m)%2n?-1n:1n),p)}
let tcap=e-a+1,iv=0n;
if(a){let M=p**BigInt(tcap),u=evalB(n,p,e,tcap,[mod(-1n,M),1n],[1n])[0]||0n;if(!u)return null;while(u%p===0n){u/=p;iv++}}
let layers=[];for(let j=1;h.length>1;j++){if(a&&j>=tcap)return null;if(j>40)throw Error("depth");v+=BigInt(h.length-1);layers.push(h.length-1);let k=j+1,t=teich(h,r,p,k),w=evalB(n,p,e,k,h,t),div=p**BigInt(j);if(w.some(c=>c%div))throw Error("layer");let w0=red(w.map(c=>c/div),p),next=gcd(h,w0,p);if(!oddOnly)unit=mod(unit*norm(w0,divrem(h,next,p)[0],p),p);h=next}
return {v:P*v+(P-1n)*iv,sign:oddOnly?null:scalarPow(unit,(p-1n)/2n,p),layers}}
function igcd(a,b){while(b)[a,b]=[b,a%b];return a}
function bareiss(a){let d=1n,s=1n;for(let i=0;i<a.length-1;i++){let j=i;while(j<a.length&&a[j][i]===0n)j++;if(j===a.length)return 0n;if(j!==i){[a[i],a[j]]=[a[j],a[i]];s=-s}let v=a[i][i];for(j=i+1;j<a.length;j++)for(let k=i+1;k<a.length;k++)a[j][k]=(a[j][k]*v-a[j][i]*a[i][k])/d;for(j=i+1;j<a.length;j++)a[j][i]=0n;d=v}return s*a[a.length-1][a.length-1]}
function exact(n){let L=1n;for(let i=1n;i<=BigInt(n);i++)L=L*i/igcd(L,i);let a=Array(n).fill(0n);// x^n=1; coefficient of x^n is L/n, not L.
a[0]=L+L/BigInt(n);for(let i=1;i<n;i++)a[i]=L/BigInt(i);let mat=Array.from({length:n-1},()=>Array(n-1).fill(0n));for(let j=0;j<n-1;j++){let v=Array(n).fill(0n);for(let i=0;i<n;i++)v[(i+j)%n]=a[i];for(let i=0;i<n-1;i++)mat[i][j]=v[i]-v[n-1]}return bareiss(mat)}
let counts={full:0,odd:0,singular:0,ramified:0,ramifiedOdd:0,skipped:0,maxDepth:0};
for(const n of [9,25,49,81,121]){let E=exact(n);if(!E)throw Error("zero norm");for(const pp of [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113]){let p=BigInt(pp);if(pp>n)continue;let u=E,v=0n;while(u%p===0n){v++;u/=p}let sign=scalarPow(mod(u,p),(p-1n)/2n,p),a=filtration(BigInt(n),p);if(a){if(a.v!==v||a.sign!==sign)throw Error(`full n=${n} p=${p}: ${a.v},${a.sign} != ${v},${sign}`);counts.full++;if(a.layers.length)counts.singular++;if(n%pp===0)counts.ramified++;counts.maxDepth=Math.max(counts.maxDepth,a.layers.length)}else counts.skipped++;
let b=filtration(BigInt(n),p,true);if(b){if(b.v%2n!==v%2n)throw Error(`odd n=${n} p=${p}`);counts.odd++;if(n%pp===0)counts.ramifiedOdd++}}
}
let big=[];for(const [s,p] of [[1336715n,11n],[22127681535n,11n],[252397257085n,61n],[10131n,11n],[10065n,11n]]){let a=filtration(s*s,p);if(!a)throw Error("unexpected deep example");if(a.v%2n!==1n&&a.sign!==p-1n)throw Error("not witness");big.push({s:String(s),p:String(p),v:String(a.v),sign:String(a.sign),layers:a.layers})}
let deep=[];for(const [s,p] of [[87n,13n],[115n,11n],[205n,11n],[225n,11n],[325n,11n]]){let n=s*s,a=filtration(n,p);if(!a||a.layers.length<2||n%p===0n)throw Error("deep control");let e=0,q=1n;while(q*p<=n){q*=p;e++}let m=n/q,M=p**BigInt(a.layers.length+1),v=0n,roots=0;for(let x=2n;x<p;x++){let h=0n;for(let i=1n;i<=m;i++)h=mod(h+scalarPow(x,i,p)*inv(i,p),p);if(h||scalarPow(x,n,p)!==1n)continue;roots++;let t=scalarPow(x,p**BigInt(a.layers.length),M),w=q,z=1n;for(let j=1n;j<=n;j++){z=mod(z*t,M);let b=j,d=0;while(b%p===0n){b/=p;d++}w=mod(w+p**BigInt(e-d)*inv(b,M)*z,M)}if(!w)throw Error("direct precision");while(w%p===0n){v++;w/=p}}if(roots!==a.layers[0]||v!==a.v)throw Error("independent deep split control");deep.push({s:String(s),p:String(p),v:String(a.v),sign:String(a.sign),layers:a.layers})}

// Wild double filtration, direct Horner in two variables for small controls.
// Coefficients in T are polynomials modulo a tame monic lift.
function wildLayer(n,p,l){
 let q=1n,e=0,r=n;while(q*p<=n){q*=p;e++}while(r%p===0n)r/=p;
 let m=n/q,K=[0n];for(let j=1n;j<=m;j++)K.push(mod(m*inv(j,p),p));
 let g=gcd(K,sub(pow([0n,1n],r,K,p),[1n],p),p);
 let E=Number((p-1n)*p**BigInt(l-1)),J=Array(E+1).fill(0n),z0=p**BigInt(l-1);
 for(let k=0n;k<p;k++){let d=k*z0,b=1n;for(let i=0n;i<=d;i++){J[Number(i)]+=b;b=b*(d-i)/(i+1n)}}
 if(J[E]!==1n)throw Error("wild monic");let V=0n,exits=[];
 for(let v=0;g.length>1;v++){
  if(v>20)throw Error("wild depth limit");
  let M=p**BigInt(v+1),t=teich(g,r,p,v+1),w=Array.from({length:E},()=>[]);
  function timesRoot(w){
   let u=Array.from({length:E+1},()=>[]);
   for(let i=0;i<E;i++){let a=mm(w[i],t,g,M);u[i]=add(u[i],a,M);u[i+1]=add(u[i+1],a,M)}
   let top=u[E];for(let i=0;i<E;i++)u[i]=sub(u[i],scale(top,J[i],M),M);return u.slice(0,E)
  }
  for(let j=n;j>=1n;j--){let b=j,d=0;while(b%p===0n){b/=p;d++}
   w[0]=add(w[0],[mod(p**BigInt(e-d)*inv(b,M),M)],M);w=timesRoot(w)}
  w[0]=add(w[0],[mod(q,M)],M);
  let pv=p**BigInt(v),next=g;
  for(let i=0;i<E;i++){
   if(w[i].some(c=>c%pv))throw Error("wild layer divisibility");
   let W=red(w[i].map(c=>c/pv),p),g2=gcd(next,W,p),k=next.length-g2.length;
   if(k){let weight=BigInt(E*v+i);V+=weight*BigInt(k);exits.push({v,i,k,weight:String(weight)})}next=g2
  }g=next
 }
 return {V,exits}
}
// Independent exact norm for pure wild order p^l; work in Z[X]/Phi_(p^l).
function exactPureWild(n,p,l){
 let d=Number(p**BigInt(l-1)),E=Number((p-1n)*BigInt(d)),phi=Array(E+1).fill(0n);
 for(let j=0;j<=E;j+=d)phi[j]=1n;
 let L=1n;for(let j=1n;j<=n;j++)L=L*j/igcd(L,j);
 function shift(w){let u=[0n,...w],top=u.pop();for(let j=0;j<E;j++)u[j]-=top*phi[j];return u}
 let w=Array(E).fill(0n);for(let j=n;j>=1n;j--){w[0]+=L/j;w=shift(w)}w[0]+=L;
 let A=Array.from({length:E},()=>Array(E).fill(0n));for(let j=0;j<E;j++){for(let i=0;i<E;i++)A[i][j]=w[i];w=shift(w)}
 let z=bareiss(A),v=0n;if(!z)throw Error("wild zero");while(z%p===0n){z/=p;v++}return {v,unit:mod(z,p)}
}
let wild=[];for(const [n,p,a] of [[225n,3n,2],[5625n,3n,2]]){ // 75² has a=2, r=625
 for(let l=1;l<=a;l++){let w=wildLayer(n,p,l),o=exactPureWild(n,p,l);
 // At p=3, the sole possible nonzero singular root of H_m is 1;
 // hence every other tame fibre is a unit, and the pure wild norm is the full valuation.
 if(w.V!==o.v||o.unit!==1n)throw Error("wild norm comparison");
 wild.push({n:String(n),p:String(p),l,v:String(w.V),exits:w.exits,oracleUnit:String(o.unit)})
 }}

return {counts,big,deep,wild};
}
console.log(JSON.stringify(replay(),null,2));
