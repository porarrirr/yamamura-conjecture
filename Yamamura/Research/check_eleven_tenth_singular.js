"use strict";
const p=11,mod=(a,M=p)=>(a%M+M)%M;
const ok=(x,m)=>{if(!x)throw Error(m)};
function pow(x,n){let a=1;while(n){if(n%2)a=a*x%p;x=x*x%p;n=Math.floor(n/2);}return a;}
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
function divide(A,B){let a=A.slice(),c=Array(Math.max(0,A.length-B.length+1)).fill(0),i=pow(B.at(-1),p-2);
 for(let j=c.length-1;j>=0;j--){const v=a[j+B.length-1]*i%p;c[j]=v;for(let k=0;k<B.length;k++)a[j+k]=mod(a[j+k]-v*B[k]);}
 return [trim(c),trim(a)];}
function factors(A){
 const out=[];for(let d=1;2*d<=A.length-1;d++){
  for(let i=0;i<p**d;i++){
   const B=Array.from({length:d},(_,j)=>Math.floor(i/p**j)%p);B.push(1);
   let C;while(A.length>=B.length&&!(C=divide(A,B))[1].length){out.push(B);A=C[0];}
   if(2*d>A.length-1)break;
  }
 }if(A.length>1)out.push(A);return out;}
const gcd=(a,b)=>b?gcd(b,a%b):a;
function primeFactors(n){const z=[];for(let j=2;j*j<=n;j++)if(n%j===0){z.push(j);while(n%j===0)n/=j;}if(n>1)z.push(n);return z;}
function field(F){
 const d=F.length-1,dsize=p**d-1;
 const one=Array(d).fill(0);one[0]=1;
 const x=Array(d).fill(0);if(d===1)x[0]=mod(-F[0]);else x[1]=1;
 const mul=(a,b)=>{const z=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)if(a[i]&&b[j])z[i+j]=mod(z[i+j]+a[i]*b[j]);for(let j=z.length-1;j>=d;j--)if(z[j])for(let i=0;i<d;i++)z[j-d+i]=mod(z[j-d+i]-z[j]*F[i]);return z.slice(0,d);};
 const fp=(a,n)=>{let z=one;while(n){if(n%2)z=mul(z,a);n=Math.floor(n/2);if(n)a=mul(a,a);}return z;};
 const eqone=a=>a.every((v,i)=>v===one[i]), sub=(a,b)=>a.map((x,i)=>mod(x-b[i]));
 const ch=a=>{let z=fp(a,dsize/2);ok(z.slice(1).every(x=>!x)&&[0,1,p-1].includes(z[0]),"field character");return z[0]===p-1?-1:z[0];};
 let o=dsize;ok(eqone(fp(x,o)),"field order");for(const l of primeFactors(o))while(o%l===0&&eqone(fp(x,o/l)))o/=l;
 const c=ch(sub(x,one));return {F,o,sign:n=>o===1?1:c*ch(sub(fp(x,n%o),one))};
}
function cubic(m){return Array.from({length:m},(_,j)=>m*pow(j+1,p-2)%p);}
function normGeo(U,n){
 const add=(a,b)=>{const c=Array(Math.max(a.length,b.length)).fill(0);for(let i=0;i<c.length;i++)c[i]=mod((a[i]??0)+(b[i]??0));return trim(c);};
 const mult=(a,b)=>{if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return divide(c,U)[1];};
 function geo(k){if(!k)return [[1],[]];const [u,v]=geo(Math.floor(k/2)),x=mult(u,u),y=add(v,mult(u,v));return k%2?[mult(x,[0,1]),add(y,x)]:[x,y];}
 let A=U,B=geo(n)[1],z=1;while(B.length>1){const d=A.length-1,e=B.length-1,C=divide(A,B)[1];if(!C.length)return 0;if(d*e%2)z=-z;z=mod(z*pow(B.at(-1),d-C.length+1));[A,B]=[B,C];}
 return B.length?mod(z*pow(B[0],A.length-1)):0;
}

function uinv(a,M){let x=1,y=0,b=M;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}ok(a===1,"unit");return mod(x,M);}
function pair(k){return [[1,0],[0,1],[-1,-1]][mod(k,3)];}
function add(a,b,M){return [mod(a[0]+b[0],M),mod(a[1]+b[1],M)];}
function scale(a,c,M){return a.map(x=>mod(x*c,M));}
function norm(a,M){return mod(a[0]*a[0]-a[0]*a[1]+a[1]*a[1],M);}
function H(b,shift,M){let t=[0,0];for(let j=1;j<=b;j++)if(j%11)t=add(t,scale(pair(j*shift),uinv(j,M),M),M);return t;}
function cQ(){return divide(cubic(10),[1,1,1])[0];}
function cSign(s,Q){const den=[0,0];for(let j=0;j<Q.length;j++){const v=pair(j);den[0]+=Q[j]*v[0];den[1]+=Q[j]*v[1];}return mod(normGeo(Q,s*s)*uinv(norm(den,11),11));}
function digit(b,e){const t=H(10,1,121);ok(t.every(x=>x%11===0),"singular base");
 let z=add(t.map(x=>x/11),H(b,-1,11),11); // multiply by t
 const w=H(b,-1,11);z=add(t.map(x=>x/11),[-w[1],w[0]-w[1]],11);
 return add(z,[e===1?1:0,0],11);}
function check(){
 const Q=cQ(), C=[];
 for(let s=3;s<660;s+=6)if(s%11)C.push([s,cSign(s,Q)]);
 const seq=Array.from({length:11},(_,b)=>[b,digit(b,2),norm(digit(b,2),11),digit(b,1),norm(digit(b,1),11)]);
 return {Q,complement:[...new Set(C.map(x=>x[1]))],C:C.slice(0,10),seq};
}

const memo=new Map();
function unitSum(L,M){L%=M;const k=L+","+M;if(memo.has(k))return memo.get(k);let v=0;
 for(let j=1;j<=L;j++)if(j%11)v=mod(v+uinv(j,M),M);memo.set(k,v);return v;}
function scalar(z,K){let a=0;for(let j=0;j<K;j++){a+=11**j*unitSum(Math.floor(z/11**(K-1-j)),11**(K-j));}return mod(a,11**K);}
function tree(){let v=[10],rows=[];for(let K=1;K<=8;K++){
  if(K>1)v=v.flatMap(z=>Array.from({length:11},(_,b)=>11*z+b));
  const all=v.length;v=v.filter(z=>scalar(z,K)===0);rows.push([K,all,v.map(z=>z.toString(11))]);
  if(!v.length)break;
 }return rows;}

function direct(z,K){let a=0;for(let j=0;j<K;j++){const M=11**(K-j),L=Math.floor(z/11**(K-1-j));let h=0;for(let i=1;i<=L;i++)if(i%11)h=mod(h+uinv(i,M),M);a+=11**j*h;}return mod(a,11**K);}
function replay(){
 const A=check(),t=tree();ok(JSON.stringify(t.map(x=>x[2]))===JSON.stringify([["a"],["a0","a3","a7","aa"],["a74","a76"],["a744","a746"],[]]),"bounded identity tree");
 let tests=0;for(let K=1;K<=5;K++){const prefix=K===1?[10]:t[K-2][2].flatMap(z=>Array.from({length:11},(_,b)=>11*parseInt(z,11)+b));
 for(const z of prefix){ok(direct(z,K)===scalar(z,K),"uncompressed identity control");tests++;}}
 const pos=new Set([1,3,4,5,9]), Q=A.Q;
 let cube=0,nocube=0;
 for(let s=1;s<660;s+=2)if(s%11){if(s%3){ok(pos.has(normGeo(cubic(10),s*s)),"nonsingular square");nocube++;}
 else{ok(pos.has(cSign(s,Q)),"cube complement square");cube++;}}
 for(const [b,v,N] of A.seq){
  const check=add(H(10,1,121),scale(H(110+b,-1,11),11,121),121);
  ok(check.every((x,i)=>x===11*v[i])&&N!==0,"unblocked cube lift");
 }
 const controls=[117,1287,1293,14223,14421,1745007].map(s=>{const n=s*s;let e=0;while(11**(e+1)<=n)e++;let a=0,d=n;while(d%11===0){d/=11;a++;}
 const z=Math.floor(n/11**(e-4)),v=e>=5?scalar(z,5):null;let h=v===null?0:v;if(h){let w=0;while(h%11===0){h/=11;w++;}h=w;}
 const b=Math.floor(n/11**(e-1))-110;
 return [s,n,e,a,b,h,pow(norm(digit(b,2),11),5)];
 });
 ok(controls.at(-1)[5]===4,"depth-four actual prefix");
 const q=47835n*11n**4n,N=q*q,P=11n**16n,Q2=1n<<BigInt(N.toString(2).length-1),zz=Number(N/11n**12n);
 ok(2n*N>=3n*Q2&&4n*N<7n*Q2&&N>=10n*P&&N<11n*P,"deep hard square");
 ok(Math.floor(zz/11).toString(11)==="a746"&&scalar(zz,5)%11**4===0&&scalar(zz,5)!==0,"deep actual valuation");
 return {cube,nocube,tests,controls,tree:t,digits:A.seq,deepHard:[String(q),String(N),scalar(zz,5)]};
}
console.log(JSON.stringify(replay(),null,2));
