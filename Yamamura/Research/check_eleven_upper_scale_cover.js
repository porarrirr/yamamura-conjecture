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
function replay(){
 const rows=[];let controls=0;
 for(let m=2;m<=10;m++){
  const U=cubic(m),fs=factors(U).map(field);
  let L=11;for(const {o} of fs)L=L/gcd(L,o)*o;
  const ch=s=>fs.reduce((a,f)=>a*f.sign(s*s),1);
  const hist={"-1":0,"0":0,"1":0};let first=null,shared=null;
  for(let s=1;s<=Math.min(L,1001);s+=2){if(s%11===0)continue;const sign=ch(s),R=normGeo(U,s*s),e=pow(R,5);
   ok(sign===(e===10?-1:e),"independent resultant");controls++;hist[sign]++;
   if(sign===-1){first??=s;if(s%3===0&&[2,3].includes(s%5))shared??=s;}
  }
  rows.push({m,L,fs:fs.map(x=>[x.F,x.o]),hist,first,shared,ch});
 }
 ok(rows.find(r=>r.m===10).hist["-1"]===0&&controls===2700,"scope controls");
 const W=214358870n;
 let scales=0;for(let e=1;e<=250;e++){const P=11n**BigInt(e);let Q=1n;while(3n*Q<4n*P)Q*=2n;
  ok(7n*2n*Q<=40n*P,"two full quarters");
  for(const q of [Q,2n*Q]){const L=3n*q/2n,H=7n*q/4n;let best=0n;
   for(let m=2n;m<=9n;m++){const a=L>m*P?L:m*P,b=H<(m+1n)*P?H:(m+1n)*P;if(b-a>best)best=b-a;}
   ok(best*9n>=P,"overlap bound");
  }scales++;
 }
 ok(11n**20n>3240n*W*W,"root interval longer than maximum period");
 const seeds=[];
 function isqrt(x){let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){const b=(a+x/a)/2n;if(b>=a)return a;a=b;}}
 for(const z of rows.filter(x=>x.m>=6&&x.m<=9)){
   let found=false;
   const w=BigInt(z.L/gcd(z.L,2)*2),r=BigInt(z.first),m=BigInt(z.m);
   for(let e=1;!found&&e<=60;e++){const P=11n**BigInt(e),lo=m*P,hi=(m+1n)*P;
    let q=1n<<BigInt(Math.max(2,lo.toString(2).length-2));
    for(;3n*q/2n<hi;q*=2n){const a=lo>3n*q/2n?lo:3n*q/2n,b=hi<7n*q/4n?hi:7n*q/4n;if(a>=b)continue;
     const S=isqrt(a-1n)+1n,c=S<=r?r:r+(S-r+w-1n)/w*w;
     if(c*c<b){seeds.push([z.m,e,String(c),String(c*c)]);found=true;break;}
    }
   }ok(found,"explicit hard seed");
 }
 return {rows,controls,scales,seeds};
}
console.log(JSON.stringify(replay(),null,2));
