/* Exact arithmetic controls; finite checks are not a proof. Run with Node.js. */
function check(){
 const assert=(x,s)=>{if(!x)throw Error(s)};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
 const mod=(a,m)=>(a%m+m)%m;
 const pow=(a,e,m)=>{let b=1n;a=mod(a,m);while(e){if(e&1n)b=b*a%m;a=a*a%m;e>>=1n}return b};
 const isprime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
 const primes=n=>Array.from({length:n-1},(_,i)=>i+2).filter(isprime);
 const lcm=n=>{let L=1n;for(let j=2n;j<=BigInt(n);j++)L=L/gcd(L,j)*j;return L};
 const det=M=>{let A=M.map(row=>row.slice()),d=1n,sign=1n,N=A.length;for(let k=0;k<N-1;k++){if(A[k][k]===0n){let i=k+1;while(i<N&&A[i][k]===0n)i++;if(i===N)return 0n;[A[k],A[i]]=[A[i],A[k]];sign=-sign}let p=A[k][k];for(let i=k+1;i<N;i++){for(let j=k+1;j<N;j++){let t=A[i][j]*p-A[i][k]*A[k][j];assert(t%d===0n,"Bareiss exact division");A[i][j]=t/d}A[i][k]=0n}d=p}return sign*A[N-1][N-1]};
 const norm=(q,L,m=0n)=>{let n=q*q,a=Array(q).fill(0n);a[0]=L;for(let j=1;j<=n;j++)a[j%q]+=L/BigInt(j);if(m)a=a.map(x=>x%m);return det(Array.from({length:q-1},(_,i)=>Array.from({length:q-1},(_,j)=>a[(i-j+q)%q]-a[(q-1-j+q)%q])))};
 const root=(a,m)=>{a=mod(a,m);return a%2n?a:m-a};
 const inv=(a,m)=>{let x=0n,y=1n,r=m,s=mod(a,m);while(s){let k=r/s;[r,s]=[s,r-k*s];[x,y]=[y,x-k*y]}assert(r===1n,"inverse");return mod(x,m)};
 let residues=0,exact=0,small=0,roots=0,large=0;let examples=[];
 for(const q0 of primes(83).filter(q=>q>2)){
   let q=BigInt(q0),n=q*q,L=lcm(q0*q0),u=L/n,a=pow(u,(q-1n)/2n,n),r=root(a,n);
   assert(r>0n&&r<n&&r%2n===1n,"odd representative");
   assert(r===1n||r>=2n*q-1n,"odd residue gap");
   let expected=pow(u,q-1n,n);
   assert(mod(norm(q0,L,n),n)===expected,"actual lower norm congruence");residues++;
   for(let t=1n;t<=2n*n;t+=2n){assert((t*t%n===expected)===(t===r||t===2n*n-r),"exact root classes");roots++;}
   if(q0<=13){
    let R=norm(q0,L),A=1n,N=R;assert(R>0n&&R%2n===1n,"positive odd norm");
    assert(R%n===expected,"integer norm congruence");exact++;
    let allEven=true,T0=1n;
    for(const p0 of primes(q0*q0)){let p=BigInt(p0),v=0;while(N%p===0n){N/=p;v++}if(!v)continue;assert(p!==q&&p!==2n,"unit prime");
      let pv=p**BigInt(v);assert(pv%q===1n,"norm residue-degree condition");
      if(pow(p,q-1n,n)===1n)assert(pv%n===1n,"lift contribution");
      else{A*=pv;if(v%2)allEven=false;else T0*=p**BigInt(v/2)}
      small++;
    }
    if(allEven){let ri=root(a*inv(T0,n),n);assert(ri*ri%n===mod(expected*inv(A,n),n),"stripped residue");large++}
   }
   if([7,29,41,59,79,83].includes(q0))examples.push([q0,String(r)]);
 }
 // A finite synthetic cancellation model, not actual harmonic norms.
 const q=7n,n=q*q,L=lcm(49),u=L/n,Q=q**3n,A0=3n**6n;
 const targetR=mod(pow(u,q-1n,Q)*(1n-n),Q),targetS=pow(u,q*(q-1n),Q);
 const xq=Array.from({length:343},(_,i)=>BigInt(i)).find(x=>x%q===1n&&x*x%Q===targetR*inv(A0,Q)%Q);
 const yq=Array.from({length:343},(_,i)=>BigInt(i)).find(y=>y%n===1n&&y*y%Q===targetS);
 assert(xq!==undefined&&yq!==undefined,"q-adic roots");
 const mods=[8n,9n,25n,Q], d=[3n,2n,3n,1n], x=[1n,1n,1n,xq],y=[3n,4n,2n,yq];
 const M=mods.reduce((a,b)=>a*b,1n);
 const crt=rs=>mod(rs.reduce((s,a,i)=>s+a*(M/mods[i])*inv(M/mods[i],mods[i]),0n),M);
 const find=(r,exclude)=>{for(let z=r;z<100000000n;z+=M)if(z>n&&!exclude.includes(z)&&isprime(Number(z)))return z;throw Error("prime search")};
 const P=find(crt(d),[]),X=find(crt(x),[P]),Y=find(crt(y),[P,X]),R=A0*P*X*X,S=P*Y*Y;
 assert(R%Q===targetR&&S%Q===targetS,"model exact q³ norm residues");
 assert(P%n===1n&&Y%n===1n&&X%q===1n,"model lift and order constraints");
 for(let i=0;i<mods.length;i++){assert(R/A0%mods[i]===d[i]*x[i]*x[i]%mods[i],"model lower unit");assert(S%mods[i]===d[i]*y[i]*y[i]%mods[i],"model upper unit")}
 assert(R*S===(3n**3n*P*X*Y)**2n,"model square");
 consoleLike({residues,exact,small,roots,large,examples,model:[P,X,Y].map(String)});
}
function consoleLike(x){console.log(JSON.stringify(x,null,2))}
check();
