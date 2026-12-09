// Finite algebraic controls only; not a test of asymptotic prime selection or Weil bounds.
const check = function check(){
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const prime=n=>{if(n<2)return false;for(let k=2;k*k<=n;k++)if(n%k===0)return false;return true};
 const pow=(a,k,m)=>{let y=1;for(a%=m;k;k=Math.floor(k/2),a=a*a%m)if(k%2)y=y*a%m;return y};
 const order=(a,p)=>{let y=a%p,k=1;while(y!==1){y=y*a%p;k++;}return k};
 const chi=(a,p)=>{a=(a%p+p)%p;return !a?0:pow(a,(p-1)/2,p)===1?1:-1};
 let count=0, cases=0,pullbacks=0,crt=0,zeros=0;
 for(let p=11;p<1600&&count<30;p++){
   if(!prime(p))continue;
   let Q=0;for(let q=3;q<=p-1;q+=2)if((p-1)%q===0&&q*q>p&&prime(q))Q=q;
   if(!Q)continue;
   const o=order(2,p);if(o%Q)continue;
   const b=o/Q,R=Math.min(4,Q-1);
   let inv=1;while((b*inv)%Q!==1)inv++;
   const h=pow(2,b*inv,p),g=2*pow(h,p-2,p)%p;
   assert(order(h,p)===Q&&pow(g,b,p)===1,"CRT components");
   count++;
   for(let d=1;d<=4;d++)for(const A of [1,3,5,7]){
     if(A%Q===0)continue;
     for(const c of [0,1,2,3]){
       const u=pow(g,pow(c,2*d,b===1?2:b)*((A*A)%(b===1?2:b))% (b===1?2:b),p);
       const f=Array.from({length:Q},(_,t)=>chi(3*(1+u*pow(h,t,p)),p));
       const M=Array.from({length:Q},(_,t)=>Array.from({length:R},(_,i)=>f[pow(i+1,2*d,Q)*t%Q]).reduce((a,x)=>a+x,0));
       let S=0,U=0,Z=0;
       for(let x=0;x<Q;x++){const t=(A*A%Q)*pow(x,2*d,Q)%Q;S+=f[t];U+=M[t];if(f[t]===0)Z++;pullbacks++}
       assert(R*S===U,"multiplier reindex");
       assert(Z<=2*d,"zero bound");
       assert(S*S*R*R<=Q*2*d*M.reduce((a,x)=>a+x*x,0),"second moment");
       zeros+=Z;cases++;
       for(let j=0;j<6;j++){
          const x=c+2*b*j;
          const lhs=pow(2,(A*A%o)*pow(x,2*d,o)%o,p);
          const rhs=u*pow(h,(A*A%Q)*pow(x,2*d,Q)%Q,p)%p;
          assert(lhs===rhs,"fixed cofactor CRT");
          crt++;
       }
     }
   }
 }
 return {primes:count,local_cases:cases,pullbacks,crt_checks:crt,zero_occurrences:zeros};
};
console.log(JSON.stringify(check()));
