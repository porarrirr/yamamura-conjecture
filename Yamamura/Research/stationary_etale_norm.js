// Exact BigInt replay, no dependencies.
function replay(){
const mod=(a,m)=>(a%m+m)%m;
function inv(a,m){let b=m,x=1n,y=0n;a=mod(a,m);while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("nonunit");return mod(x,m)}
function trim(a){while(a.length&&a.at(-1)===0n)a.pop();return a}
function add(a,b,m){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0n)+(b[i]||0n),m)))}
function neg(a,m){return a.map(x=>mod(-x,m))}
function scale(a,c,m){return trim(a.map(x=>mod(x*c,m)))}
function mul(a,b,m){if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],m);return trim(c)}
function div(a,b,m){a=trim(a.slice());let q=Array(Math.max(0,a.length-b.length+1)).fill(0n),v=inv(b.at(-1),m);while(a.length>=b.length){let i=a.length-b.length,c=mod(a.at(-1)*v,m);q[i]=c;for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-c*b[j],m);trim(a)}return [trim(q),a]}
const rem=(a,b,m)=>div(a,b,m)[1];
const mm=(a,b,h,m)=>rem(mul(a,b,m),h,m);
function pow(a,k,h,m){let z=rem([1n],h,m);a=rem(a,h,m);while(k){if(k&1n)z=mm(z,a,h,m);k>>=1n;if(k)a=mm(a,a,h,m)}return z}
function geom(n,h,m){if(!n)return [rem([1n],h,m),[]];let [a,b]=geom(n/2n,h,m),u=mm(a,a,h,m),v=add(b,mm(a,b,h,m),m);return n%2n?[mm(u,[0n,1n],h,m),add(v,u,m)]:[u,v]}
function gcd(a,b,p){while(b.length)[a,b]=[b,rem(a,b,p)];return scale(a,inv(a.at(-1),p),p)}
function det(a){let n=a.length,z=1n,sign=1n;for(let i=0;i<n-1;i++){let j=i;while(j<n&&!a[j][i])j++;if(j===n)return 0n;if(j!==i){[a[i],a[j]]=[a[j],a[i]];sign=-sign}let t=a[i][i];for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++){let v=a[j][k]*t-a[j][i]*a[i][k];if(v%z)throw Error("Bareiss");a[j][k]=v/z}for(let j=i+1;j<n;j++)a[j][i]=0n;z=t}return n?sign*a[n-1][n-1]:1n}
function norm(a,h,m){let d=h.length-1;if(!d)return 1n;let c=rem(a,h,m),cols=[];for(let i=0;i<d;i++){cols.push(c);c=mm(c,[0n,1n],h,m)}return mod(det(Array.from({length:d},(_,i)=>cols.map(c=>c[i]||0n))),m)}
function valuation(a,p){let v=0;while(a&&a%p===0n){a/=p;v++}return v}
function coeff(q,j,p,m){let a=q,b=j;while(b%p===0n){a/=p;b/=p}return mod(a*inv(b,m),m)}
function params(n,p){let q=1n,e=0;while(q*p<=n){q*=p;e++}return [q,e,n/q]}
function compressed(n,p,M,stationary=true){
 if(n%p===0n||p===2n||n<p)throw Error("hypotheses");
 let [q,e,m]=params(n,p),P=p**BigInt(M);
 let H=[0n];for(let j=1n;j<=m;j++)H.push(inv(j,p));
 let h=scale(H,m,p),D=gcd(h,geom(n,h,p)[1],p),d=D.length-1;
 let dh=mul(D,h,p),[Q,rr]=div(geom(n,dh,p)[1],D,p);if(rr.length)throw Error("quotient");
 let N=n-1n-BigInt(d),C=norm(Q,h,p);
 if((N*m)%2n)C=mod(-C,p);
 function sp(a,k){let v=1n;while(k){if(k&1n)v=mod(v*a,p);a=mod(a*a,p);k>>=1n}return v}
 C=mod(C*sp(inv(m,p),N),p);if(!C)throw Error("complement");
 if(!d)return {v:0,u:C,d};
 let L=Math.max(0,e-M+1),w=p**BigInt(L),limit=n/w;
 let k=stationary?Math.max(1,Math.ceil((M-e)/2)):M;
 let b=p**BigInt(k-1),u=b*inv(b,n);
 let beta=pow([0n,1n],u,D,P);
 let y=stationary?pow(beta,w,D,P):beta;
 let v=rem([mod(q,P)],D,P),t=rem([1n],D,P);
 for(let j=1n;j<=limit;j++){t=mm(t,y,D,P);v=add(v,scale(t,coeff(q/w,j,p,P),P),P)}
 let R=norm(v,D,P);
 if(!R)return {v:null,u:null,d};
 let a=valuation(R,p);return {v:a,u:mod(R/(p**BigInt(a))*C,p),d};
}
function direct(n,p,M){let [q]=params(n,p),P=p**BigInt(M),G=Array(Number(n)).fill(1n),A=[mod(q,P)];for(let j=1n;j<=n;j++)A.push(coeff(q,j,p,P));let R=norm(A,G,P);return R?{v:valuation(R,p),u:mod(R/(p**BigInt(valuation(R,p))),p)}:{v:null,u:null}}
let checks=0,singular=0,deep=0,zeros=0,comparisons=0;
for(const p of [3n,5n,7n,11n,13n,17n,19n])for(let n=p;n<=69n;n+=1n){if(n%p===0n||n%4n!==1n)continue;for(const M of [1,2,3,5]){let a=compressed(n,p,M),b=compressed(n,p,M,false),c=direct(n,p,M);if(a.v!==b.v||a.u!==b.u||a.v!==c.v||a.u!==c.u)throw Error(JSON.stringify({n:String(n),p:String(p),M,a:String(a.u),b:String(b.u),c:String(c.u)}));checks++;singular+=Number(a.d>0);deep+=Number(a.v!==null&&a.v>=2);zeros+=Number(a.v===null)}}
for(const p of [3n,5n,7n,11n,13n,17n,19n])for(const n of [945n,1165n,1205n,1989n,1000000000001n,100000000000000000001n])if(n>=p&&n%p){for(const M of [2,3,4]){let a=compressed(n,p,M),b=compressed(n,p,M,false);if(a.v!==b.v||a.u!==b.u)throw Error("large mismatch");comparisons++}}
let examples=[];for(const [n,p] of [[945n,11n],[1165n,11n],[1205n,11n],[1989n,19n]]){let r=compressed(n,p,4);examples.push([String(n),String(p),r.v,String(r.u),r.d])}

function igcd(a,b){while(b)[a,b]=[b,a%b];return a}
function isqrt(a){let lo=0n,hi=1n;while(hi*hi<=a)hi*=2n;while(hi-lo>1n){let x=(hi+lo)/2n;if(x*x<=a)lo=x;else hi=x}return lo}
function leg(a,p){let x=1n,k=(p-1n)/2n;while(k){if(k&1n)x=mod(x*a,p);a=mod(a*a,p);k>>=1n}return x}
let prefixChecks=0,prefixSingular=0,prefixUnresolved=0,prefixOdd=0;
for(const p of [3n,5n,7n,11n,13n,17n,19n])for(const M of [2,3])for(let m=1n;m<=3n&&m<p;m++){
 let T=p-1n;for(let j=2n;j<=m;j++){let x=p**j-1n;T=T/igcd(T,x)*x}
 let step=2n*T*p, a=2;while(p**BigInt(a)<100n*p**BigInt(M)*step*step)a++;
 for(const digit of [0n,1n,p-1n])for(const res of [1n,3n,5n,7n,11n]){
  let B=m*p**BigInt(M-1)+digit;
  function makeSquare(k,want){let low=B*p**BigInt(k),high=(B+1n)*p**BigInt(k);let s=isqrt(low);if(s*s<low)s++;let y=res+2n*T*mod((want-res)*inv(2n*T,p),p);s+=mod(y-s,step);if(s*s>=high)throw Error("prefix interval");return s*s}
  let n=makeSquare(a,1n),n2=makeSquare(a+2,2n),x=compressed(n,p,M,false),y=compressed(n2,p,M,false);
  if(mod(n-n2,T)!==0n||n%p===0n||n2%p===0n||n%4n!==1n||n2%4n!==1n)throw Error("bad test");
  if(x.d!==y.d||x.v!==y.v||(x.v!==null&&leg(x.u,p)!==leg(y.u,p)))throw Error("prefix invariance");
  prefixChecks++;prefixSingular+=Number(x.d>0);prefixUnresolved+=Number(x.v===null);prefixOdd+=Number(x.v!==null&&x.v%2===1);
 }
}
return {checks,singular,deep,zeros,comparisons,examples,prefixChecks,prefixSingular,prefixUnresolved,prefixOdd}
}
console.log(replay());
