const P=19, pp=P*P;
const ck=(b,s)=>{if(!b)throw Error(s);};
const mod=(x,p=P)=>(x%p+p)%p;
const ip=(x,e,p=P)=>{let v=1;while(e){if(e%2)v=v*x%p;x=x*x%p;e=Math.floor(e/2);}return v;};
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const mul=(a,b,q=P)=>{
 if(!a.length||!b.length)return [];
 const c=Array(a.length+b.length-1).fill(0);
 a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return trim(c.map(x=>mod(x,q)));
};
const div=(a,b,q=P)=>{
 a=a.slice();const u=ip(b.at(-1),q===P?P-2:P*(P-1)-1,q),z=Array(Math.max(0,a.length-b.length+1)).fill(0);
 while(a.length>=b.length){const j=a.length-b.length,w=a.at(-1)*u%q;z[j]=w;
 for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-w*b[i],q);trim(a);}
 return [trim(z),a];
};
const rem=(a,b,q=P)=>div(a,b,q)[1];
const gcd=(a,b)=>{while(b.length)[a,b]=[b,rem(a,b)];const v=ip(a.at(-1),P-2);return a.map(x=>x*v%P);};
const sub=(a,b,q=P)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)-(b[i]??0),q)));
const add=(a,b,q=P,k=1)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)+k*(b[i]??0),q)));
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const rpow=(x,e,f,q=P)=>{
 let v=[1];while(e){if(e%2)v=rem(mul(v,x,q),f,q);x=rem(mul(x,x,q),f,q);e=Math.floor(e/2);}return v;
};
const inv43=v=>ip(v,P-2),inv1849=v=>ip(v,P*(P-1)-1,pp);
const x=[0,1];for(let j=2;j*j<=631;j++)ck(631%j!==0,"631 prime");
const exactDivide=(a,b)=>{const [q,r]=div(a,b);ck(!r.length,"polynomial exact division");return q;};
const norm=(a,C)=>{const r=rpow(a,1+P+P*P,C);ck(r.length===1,"nonzero norm digit");return r[0];};
const detNorm=(u,C)=>{
 const d=C.length-1,A=Array.from({length:d},()=>Array(d).fill(0));
 for(let j=0;j<d;j++){
  const v=rem(Array(j).fill(0).concat(u),C);
  for(let i=0;i<d;i++)A[i][j]=v[i]??0;
 }
 let det=1;
 for(let i=0;i<d;i++){
  let j=i;while(j<d&&!A[j][i])j++;if(j===d)return 0;
  if(j!==i){[A[j],A[i]]=[A[i],A[j]];det=mod(-det);}
  det=det*A[i][i]%P;const v=inv43(A[i][i]);
  for(let k=i+1;k<d;k++){const a=A[k][i]*v%P;for(let l=i;l<d;l++)A[k][l]=mod(A[k][l]-a*A[i][l]);}
 }
 return det;
};
const directLayer=(m,d,e,F)=>{
 const h=F.length-1,w=rpow(x,P**h,F,pp),w0=rpow(w,P**(e%h),F,pp),w1=rpow(w,P**((e+h-1)%h),F,pp);
 // w is a Teichmuller lift; reduction of x as a root also handles degree 1.
 let a=e===1?[P]:[],v=[1],u=[1];
 for(let j=1;j<=m;j++){
  v=rem(mul(v,w0,pp),F,pp);a=add(a,v,pp,inv1849(j));
 }
 for(let j=1;j<=m*P+d;j++){
  u=rem(mul(u,w1,pp),F,pp);
  if(j%P)a=add(a,u,pp,P*inv43(j%P));
 }
 ck(a.every(v=>v%P===0),"direct normalized zero at p");return trim(a.map(v=>v/P));
};

const band=(N,p)=>{let q=1n,e=0;while(q*p<=N){q*=p;e++;}return {e,q,m:Number(N/q)};};
const bigpow=(x,e,F)=>{let y=[1];while(e){if(e&1n)y=rem(mul(y,x),F);x=rem(mul(x,x),F);e>>=1n;}return y;};
const H=[0,...Array.from({length:5},(_,i)=>inv43(i+1))],S=mul([12,1],[2,1]),D=mul(S,[18,1]),M=mul(H,D);

const N=3n**98n,{e:e0,q:Q0,m}=band(N,19n);
ck(m===5&&e0>=2,"fixed p19 leading band");
const d=Number((N/(Q0/19n))%19n);
const mask=gcd(H,sub(bigpow(x,N,H),[1]));ck(eq(mask,S),"entire q-free derivative mask");
const V=exactDivide(sub(bigpow(x,N,M),[1]),D),R=detNorm(V,H);
ck(R===3&&d===5,"exact regular quotient and phase");
const digits=[7,17].map(z=>(directLayer(m,d,e0,[mod(-z),1])[0]??0));
const U=mod(R*digits[0]*digits[1]);
ck(eq(digits,[18,15])&&U===12&&ip(U,9)===18,"angular nonresidue survives any ramified valuation");
const row=[];
for(const a of [1,5,9,64]){
 const n=N*19n**BigInt(2*a),{e,q,m:mv}=band(n,19n),dn=Number((n/(q/19n))%19n);
 const next=[7,17].map(z=>(directLayer(mv,dn,e,[mod(-z),1])[0]??0));
 ck(e===e0+2*a&&mv===m&&dn===d&&eq(next,digits),"actual tower digits");
 row.push({a,e,m:mv,d:dn});
}
const n0=N*19n**10n,T=1n<<BigInt(n0.toString(2).length-1),l=n0-3n*T/2n,h=7n*T/4n-n0;
ck(l>0n&&h>0n,"exact strict-Q3 anchor");
const Mgrid=n0/(l<h?l:h)+2n;
console.log({N:String(N),Nexp:98,m,d,e0,mask,R,digits,U,anchor:String(n0),grid:String(Mgrid),controls:row});
