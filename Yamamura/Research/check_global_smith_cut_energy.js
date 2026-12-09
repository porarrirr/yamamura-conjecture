function check(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const mod=(a,p)=>(a%p+p)%p;
 const pow=(a,k,p)=>{let v=1;while(k){if(k%2)v=v*a%p;a=a*a%p;k=Math.floor(k/2)}return v};
 const inv=(a,p)=>{a=mod(a,p);let x=1;while(x<p&&a*x%p!==1)x++;assert(x<p,"inverse");return x};
 const dot=(a,b)=>a.reduce((t,x,i)=>t+x*b[i],0);
 const sum=(xs)=>xs.reduce((a,b)=>a+b,0);
 function energy(bs,mask){let u=bs[0].map((_,j)=>sum(bs.map((b,i)=>((mask>>i)&1?-1:1)*b[j])));return dot(u,u)}
 function best(bs){return Math.min(...Array.from({length:2**bs.length},(_,k)=>energy(bs,k)))}
 let profiles=[];for(let a=0;a<=3;a++)for(let b=0;b<=a;b++)profiles.push([a,b]);
 let cases=0,cuts=0;
 for(const a of profiles)for(const b of profiles)for(const c of profiles)for(const d of profiles){
   let bs=[a,b,c,d],all=energy(bs,0),diag=sum(bs.map(v=>dot(v,v))),parity=sum(bs.map(sum))%2,oddLayers=a.map((_,j)=>sum(bs.map(v=>v[j]))%2);
   let maxcross=0;
   for(let mask=0;mask<16;mask++){
     let cross=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(((mask>>i)^(mask>>j))&1)cross+=dot(bs[i],bs[j]);
     let e=energy(bs,mask);assert(all-e===4*cross,"cut polarization");assert(e%2===parity&&e%4===sum(oddLayers)%4,"parity");maxcross=Math.max(maxcross,cross);cuts++;
   }
   let m=best(bs);assert(m===all-4*maxcross,"max cut");assert(m<=diag&&m<=best([a,b])+best([c,d]),"recursive divisibility valuation");assert((best([a,b])+best([c,d])-m)%2===0,"square quotient");cases++;
 }
 assert(best([[2],[4]])===4,"all-even obstruction");assert(best([[1],[1],[1]])===1,"odd control");
 const trim=(a)=>{while(a.length&&a[a.length-1]===0)a.pop();return a};
 function rem(a,b,p){a=trim(a.slice());while(a.length>=b.length&&a.length){let shift=a.length-b.length,k=a[a.length-1]*inv(b[b.length-1],p)%p;for(let j=0;j<b.length;j++)a[j+shift]=mod(a[j+shift]-k*b[j],p);trim(a)}return a}
 function mul(a,b,p){let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],p);return trim(c)}
 function gcd(a,b,p){while(b.length){let c=rem(a,b,p);a=b;b=c}let z=inv(a[a.length-1],p);return a.map(x=>x*z%p)}
 function xp(n,H,p){let a=[0,1],b=[1];while(n){if(n%2)b=rem(mul(b,a,p),H,p);n=Math.floor(n/2);if(n)a=rem(mul(a,a,p),H,p)}return b}
 function band(n,p){let e=0,z=1;while(z*p<=n){e++;z*=p}return [e,z,Math.floor(n/z)]}
 function value(n,p,r,k){let [e,z]=band(n,p),M=p**k,v=z%M;let step=p**Math.max(0,e-k+1);for(let j=step;j<=n;j+=step){let u=j,t=0;while(u%p===0){u/=p;t++}if(e-t<k)v=mod(v+p**(e-t)*inv(u,M)*pow(r,j,M),M)}return v}
 function ord(a,p){let x=a,d=1;while(x!==1){x=x*a%p;d++;assert(d<p,"order")}return d}
 function control(n,p,expected,expectGcd){
   let [e,z,m]=band(n,p),roots=[];
   if(e>0){let H=[0];for(let i=1;i<=m;i++)H.push(inv(i,p));let X=xp(n,H,p);if(!X.length)X=[0];X[0]=mod(X[0]-1,p);let g=gcd(H,trim(X),p);assert(JSON.stringify(g)===JSON.stringify(expectGcd),"full harmonic gcd");
     for(let a=2;a<p;a++){let v=0;for(let j=g.length-1;j>=0;j--)v=mod(v*a+g[j],p);if(v===0)roots.push(a)}assert(roots.length===g.length-1,"all singular factors split");
   }else{assert((p-1)%n===0,"split all roots");for(let a=2;a<p;a++)if(pow(a,n,p)===1&&value(n,p,a,1)===0)roots.push(a)}
   let out=[],counts={};for(let a of roots){let M=p*p,r=mod(a-p*((pow(a,n,M)-1)/p)*inv(mod(n*pow(a,n-1,p),p),p),M);assert(pow(r,n,M)===1,"Hensel lift");let v=value(n,p,r,2);assert(v%p===0&&v!==0,"exact depth one");let d=ord(a,p);counts[d]=(counts[d]||0)+1;out.push([a,d,r,v])}
   if(expected)assert(JSON.stringify(out)===JSON.stringify(expected),"actual row replay");
   let bs=Object.values(counts).map(x=>[x]);return {n,p,e,m,roots:out,profile:counts,allPlus:energy(bs,0),compressed:best(bs)};
 }
 const controls=[control(99,19,[[7,3,292,190],[17,9,245,95]],[5,14,1]),control(12809241,19,[[7,3,292,76],[17,9,245,342]],[5,14,1]),control(441,883,null,null)];
 assert(controls[2].compressed===1&&controls[2].allPlus===1,"single actual witness");
 return {cases,cuts,controls};
}
console.log(JSON.stringify(check(), null, 2));
