"use strict";
const mod=(a,p)=>((a%p)+p)%p;
function power(a,e,p){let x=1;while(e){if(e%2)x=x*a%p;a=a*a%p;e=Math.floor(e/2);}return x;}
function trim(a){while(a.length&&a.at(-1)===0)a.pop();return a;}
function rem(a,b,p){a=a.slice();const iv=power(b.at(-1),p-2,p);for(let i=a.length-1;i>=b.length-1;i--){const c=a[i]*iv%p,j0=i-b.length+1;if(c)for(let j=0;j<b.length;j++)a[j0+j]=mod(a[j0+j]-c*b[j],p);}
return trim(a);}
function res(a,b,p){let u=1;for(;;){if(!b.length)return 0;
 const m=a.length-1,n=b.length-1;
 if(!n)return u*power(b[0],m,p)%p;
 const c=rem(a,b,p);
 if(!c.length)return 0;
 u=mod((m*n%2?-1:1)*u*power(b.at(-1),m-c.length+1,p),p);a=b;b=c;
}}
function add(a,b,p){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>((a[i]||0)+(b[i]||0))%p));}
function mul(a,b,h,p){
 if(!a.length||!b.length)return [];
 const c=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]+a[i]*b[j])%p;
 return rem(c,h,p);
}
function geom(d,h,p){if(!d)return [[1],[]];
 const [v,g]=geom(Math.floor(d/2),h,p);
 const vv=mul(v,v,h,p),gg=add(g,mul(v,g,h,p),p);
 if(d%2)return [mul(vv,[0,1],h,p),add(gg,vv,p)];
 return [vv,gg];
}
function criterion(n,p) {
 let q=1,a=0,d=n;while(q*p<=n)q*=p;while(d%p===0){d/=p;a++;}
 const m=Math.floor(n/q), h=[q===1?1:0];
 for(let i=1;i<=m;i++)h.push(power(i,p-2,p));
 const h1=h.reduce((u,v)=>(u+v)%p,0);
 const g=geom(d,h,p)[1], sg=d*m%2===m%2?1:-1;
 // Res(G_d,H) from Res(H,G_d mod H); handle degree zero G_1.
 const rd=d===1?1:mod(sg*power(h.at(-1),d-g.length,p)*res(h,g,p),p);
 const r=mod(rd*(a&&h1===0?0:a?power(h1,p-1,p):1),p);
 const unit=r?mod((n%4>=2?-1:1)*(d%p)*r,p):0;
 return {p,a,d,q,rd,r,unit,witness:r!==0&&(a%2===1||power(unit,(p-1)/2,p)===p-1)};
}
function det(M,p){M=M.map(r=>r.slice());let z=1;
 for(let i=0;i<M.length;i++){let j=i;while(j<M.length&&!M[j][i])j++;if(j===M.length)return 0;
 if(j!==i){[M[i],M[j]]=[M[j],M[i]];z=mod(-z,p);}
 z=z*M[i][i]%p;const iv=power(M[i][i],p-2,p);
 for(let k=i+1;k<M.length;k++){const c=M[k][i]*iv%p;for(let h=i+1;h<M.length;h++)M[k][h]=mod(M[k][h]-c*M[i][h],p);}
 }return z;}
function direct(n,p,q){
 const col=Array(n).fill(0);if(q===1)col[0]=1;
 for(let i=1;i<=Math.floor(n/q);i++)col[i*q%n]=(col[i*q%n]+power(i,p-2,p))%p;
 return det(Array.from({length:n-1},(_,i)=>Array.from({length:n-1},(_,j)=>mod(col[(i-j+n)%n]-col[(n-1-j+n)%n],p))),p);
}
function search(limit,pmax){
 if(!Number.isSafeInteger(limit)||limit<5||limit>100000||!Number.isSafeInteger(pmax)||pmax<53||pmax>100000)throw Error('supported bounds: 5 <= n <= 100000; 53 <= p <= 100000');
 const primes=[];for(let p=3;p<=pmax;p+=2)if(primes.every(q=>q*q>p||p%q))primes.push(p);
 let tested=0,checks=0;const missing=[],found=[],neg=[];
 for(let n=2;n<=48;n++)for(const p of primes.filter(p=>p<55)){
   const z=criterion(n,p);if(direct(n,p,z.q)!==z.r)throw Error("determinant mismatch "+n+","+p);
   checks++;if(z.r===0&&neg.length<5)neg.push([n,p]);
 }
 if(!neg.length)throw Error("need bad norm negative controls");
 for(let n=5;n<=limit;n+=4){
   let trial;for(const p of primes){tested++;const z=criterion(n,p);if(z.witness){trial=z;break;}}
   if(!trial)missing.push(n);else found.push([n,trial.p,trial.a,trial.unit]);
 }
 return {summary:{limit,pmax,tested,determinantChecks:checks,singularControls:neg,covered:found.length,missing,
    largestWitnessPrime:Math.max(...found.map(x=>x[1])),smallPrime:found.filter(x=>x[1]<=x[0]).length,
    squareCases:found.filter(x=>Number.isInteger(Math.sqrt(x[0]))).length},
    witnesses:found};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(search(Number(process.argv[2]??2001),Number(process.argv[3]??2039))));
