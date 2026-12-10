'use strict';
const check=(a,b)=>{if(!a)throw Error(b);};

const BG=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const BP=(a,e,M)=>{let b=1n;while(e){if(e&1n)b=b*a%M;a=a*a%M;e>>=1n;}return b;};
const period=(p,m)=>{
 if(m===1)return 1n;
 let rho=1n,v=1n;for(let j=1;j<m;j++){v*=BigInt(p);const w=v-1n;rho=rho/BG(rho,w)*w;}
 let q=1;while(q<m){q*=p;rho*=BigInt(p);}return rho;
};
const powData=(p,m,n,want=false)=>{
 if(m===1)return 1;
 const D=m-1,mod=x=>(x%p+p)%p;
 const inv=x=>{for(let i=1;i<p;i++)if(mod(i*x)===1)return i;throw Error('inverse');};
 const K=Array.from({length:m},(_,i)=>mod(m*inv(i+1)));
 const mulX=a=>{const b=[0,...a],last=b.pop();return b.map((v,i)=>mod(v-last*K[i]));};
 const one=Array(D).fill(0);one[0]=1;
 const add=(a,b)=>a.map((x,i)=>mod(x+b[i]));
 const mul=(a,b)=>{let v=a,c=Array(D).fill(0);for(const w of b){for(let i=0;i<D;i++)c[i]=mod(c[i]+w*v[i]);v=mulX(v);}return c;};
 const po=r=>{if(r===0n)return [one,Array(D).fill(0)];const [u,v]=po(r>>1n);const a=mul(u,u),b=add(v,mul(u,v));return r&1n?[mulX(a),add(b,a)]:[a,b];};
 if(want)return po(n);
 let v=po(n%period(p,m))[1],M=Array.from({length:D},()=>Array(D));
 for(let j=0;j<D;j++){for(let i=0;i<D;i++)M[i][j]=v[i];v=mulX(v);}
 let z=1;
 for(let j=0;j<D;j++){
  let k=j;while(k<D&&!M[k][j])k++;if(k===D)return 0;
  if(k!==j){[M[k],M[j]]=[M[j],M[k]];z=mod(-z);}
  z=mod(z*M[j][j]);const a=inv(M[j][j]);
  for(let k=j+1;k<D;k++){const b=mod(M[k][j]*a);for(let l=j;l<D;l++)M[k][l]=mod(M[k][l]-b*M[j][l]);}
 }
 return z;
};
const gnorm=(p,m,n)=>powData(p,m,n);
const bandsN=(n,p)=>{
 let v=1n;while(v*BigInt(p)<=n)v*=BigInt(p);
 return [Number(n/v),v];
};
const quad=(x,p)=>x!==0&&Array.from({length:p-1},(_,i)=>(i+1)**2%p).includes(x);

const md=(a,p)=>(a%p+p)%p;
const isqrt=n=>{
 if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 while(true){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}
};
const cdiv=(a,b)=>(a+b-1n)/b;
const unit19=n=>{
 const j=Number(n%360n);let s=2,t=8;
 for(let i=0;i<j;i++)[s,t]=[t,md(8*t-3*s,19)];
 return md(14*(Number(BP(3n,BigInt(j),19n))-s+1),19);
};
const verifyMargins=(n,rows)=>{
 let prod=1n;
 for(const [p,L,U,B] of rows){
  check(L<n&&n<U&&p*L**B<n**B&&p*n**B<U**B,'strict phase margins at '+p);
  prod*=B;
 }
 return prod;
};
const n0=1225n*19n**30n;
const bins=[[7,1,1],[11,6,3],[13,1,1],[17,7,1]];
for(const [p,m,r] of bins){
 const [v]=bandsN(n0,p);
 check(v===m&&gnorm(p,m,n0)===r&&quad(r,p),'lower-prime square representative');
}
for(const [p,m,R] of [[11,6,80525n],[17,7,288n]]){
 const [x,g]=powData(p,m,R,true);
 check(x[0]===1&&x.slice(1).every(v=>v===0)&&g.every(v=>v===0),'exact geometric period');
 check(BP(361n,3220n,R)===1n,'degree stride preserves residue');
}
const two=1n<<BigInt(n0.toString(2).length-1);
const rows=[[2n,3n*two/2n,7n*two/4n,10n],...bins.map(([p,m],i)=>{
 const [,q]=bandsN(n0,p);return [BigInt(p),BigInt(m)*q,BigInt(m+1)*q,[21n,121n,17n,1480n][i]];
})];
check(verifyMargins(n0,rows)===639315600n&&n0%360n===145n&&unit19(n0)===12&&!quad(unit19(n0),19),'small-coordinate seed');
check(bandsN(n0,19)[0]===3,'actual witness band');
const Q=2n**1802n, pe=19n**424n;
const monomialRows=[[2n,3n*Q/2n,7n*Q/4n,21n],...[ [7n,642n,7n],[11n,521n,9n],[13n,487n,11n],[17n,441n,22n] ].map(([p,e,B])=>[p,p**e,2n*p**e,B])];
const lo=monomialRows.reduce((a,r)=>a>r[1]?a:r[1],3n*pe),hi=monomialRows.reduce((a,r)=>a<r[2]?a:r[2],4n*pe);
const x=isqrt((lo+hi)/2n),s=5n+360n*cdiv(x-5n,360n),N=s*s;
check(N>lo&&N<hi&&verifyMargins(N,monomialRows)===320166n,'monomial seed and margins');
check(N%360n===25n&&unit19(N)===14&&!quad(unit19(N),19)&&N/pe===3n,'monomial seed witness');
const sample=(H)=>{
 let m=N,vs=[Q,...monomialRows.slice(1).map(r=>r[1])],ps=monomialRows.map(r=>r[0]),z=0;
 for(let i=0;i<=H;i++){
  for(let j=0;j<ps.length;j++)while(vs[j]*ps[j]<=m)vs[j]*=ps[j];
  if(6n*vs[0]<4n*m&&4n*m<7n*vs[0]&&vs.slice(1).every(v=>m<2n*v))z++;
  m*=361n;
 }
 return z;
};
check(sample(5000)===8,'finite monomial anchor scan');
console.log(JSON.stringify({smallSeed:String(n0),periodStride:3220,smallGrid:639315600,monomialSeedDigits:String(N).length,monomialGrid:320166,sampled:sample(5000),total:5001}));


const hh=1001n,ll=1000n;
check(ll*N>hh*3n*pe&&hh*N<ll*4n*pe,'fixed band-3 has stable relative room');
for(const [p,L,U,B] of monomialRows)
 check(hh**(2n*B)<p*ll**(2n*B),'common relative room after half phases');
const eligibleGrid=monomialRows.reduce((v,r)=>v*2n*r[3],1n);
check(eligibleGrid===10245312n,'tightened phase grid');
const conductorRows=[];
for(const qs of [[1201n,2281n],[1201n,2281n,3001n],[1201n,2281n,3001n,3361n,4441n]]){
 const j=qs.length,d=qs.reduce((x,y)=>x*y,1n),M=720n*19n*d;
 const w=ll*N/(hh*d*d),a=isqrt(w)+1n,r=1n+M*cdiv(a-1n,M),n=d*d*r*r;
 check(r%M===1n&&ll*N<hh*n&&ll*n<hh*N,'actual square in fixed-margin intersection');
 check(n/pe===3n&&monomialRows.every(([,L,U])=>L<n&&n<U),'all bands retained');
 const b=unit19(n);
 check(quad(b,19)===(j%3!==2),'control support count and full sign');
 conductorRows.push({j,d:String(d),e:424,digits:String(n).length,unit19:b});
}
console.log(JSON.stringify({jointWindows:Number(eligibleGrid),arbitrarySupportControls:conductorRows}));
