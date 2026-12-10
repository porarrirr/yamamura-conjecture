'use strict';
const q=127;
const check=(b,m)=>{if(!b)throw new Error(m);};
const field=p=>{
  const mod=a=>((a%p)+p)%p;
  const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
  const inv=a=>{for(let b=1;b<p;b++)if(mod(a*b)===1)return b; throw Error('inverse zero');};
  const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)+(b[i]||0))));
  const rem=(a,b)=>{a=a.slice();const t=inv(b.at(-1));for(let i=a.length-b.length;i>=0;i--){const c=mod(a[i+b.length-1]*t);if(c)for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-c*b[j]);}return trim(a);};
  const times=(a,b,k)=>{if(!a.length||!b.length)return [];const c=Array(a.length+b.length-1).fill(0); for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return rem(c,k);};
  const recurrence=(x,n,k)=>{if(n===0)return [[1],[]];let [a,b]=recurrence(x,Math.floor(n/2),k);b=add(b,times(a,b,k));a=times(a,a,k);return n%2?[times(a,x,k),add(b,a)]:[a,b];};
  // Determinant of multiplication by s in the monic quotient.
  const norm=(s,k)=>{const d=k.length-1,A=Array.from({length:d},()=>Array(d).fill(0));let c=s;
    for(let j=0;j<d;j++){for(let i=0;i<d;i++)A[i][j]=c[i]||0;c=rem([0,...c],k);}
    let z=1;for(let i=0;i<d;i++){let j=i;while(j<d&&!A[j][i])j++;if(j===d)return 0;
      if(j!==i){[A[i],A[j]]=[A[j],A[i]];z=mod(-z);}z=mod(z*A[i][i]);const b=inv(A[i][i]);
      for(let j=i+1;j<d;j++){const f=mod(A[j][i]*b);if(f)for(let l=i;l<d;l++)A[j][l]=mod(A[j][l]-f*A[i][l]);}}
    return z;};
  // Independent check: Euclidean recurrence for the polynomial resultant.
  const resultant=(a,b)=>{
    let v=1;
    while(b.length>1){
      const d=a.length-1,e=b.length-1,r=rem(a,b);
      if(!r.length)return 0;
      if((d*e)%2)v=mod(-v);
      for(let i=0;i<d-(r.length-1);i++)v=mod(v*b.at(-1));
      [a,b]=[b,r];
    }
    if(!b.length)return 0;
    for(let i=1;i<a.length;i++)v=mod(v*b[0]);
    return v;
  };
  const square=x=>x!==0&&Array.from({length:p-1},(_,i)=>mod((i+1)**2)).includes(x);
  const classify=(m,cap=2000)=>{
    if(m===1)return {ok:true,rows:[1],repeat:0};
    const k=Array.from({length:m},(_,i)=>mod(m*inv(i+1)));
    let x=rem([0,1],k);const seen=new Map(),rows=[];
    while(!seen.has(x.join(','))){if(rows.length===cap)return {ok:false,rows,incomplete:true};seen.set(x.join(','),rows.length);const [y,s]=recurrence(x,q,k);const z=norm(s,k);
      check(z===resultant(k,s),'independent conductor norm');rows.push(z);if(!square(z))return {ok:false,rows};x=y;}
    return {ok:true,rows,repeat:seen.get(x.join(','))};
  };
  return {classify,mod,norm,times,add,rem,inv,recurrence,resultant};
};
const h=40356,n=127n**BigInt(2*h);
const band=(p)=>{const b=BigInt(p);let e=Math.floor(2*h*Math.log(127)/Math.log(p)),v=b**BigInt(e);while(v>n){v/=b;e--;}while(v*b<=n){v*=b;e++;}return [e,Number(n/v),v];};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
const pow=(a,e,m)=>{let r=1n;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n;}return r;};
const res=(p,m)=>{if(m===1)return 1;const f=field(p), k=Array.from({length:m},(_,i)=>f.mod(m*f.inv(i+1)));
let P=1n,t=1n,b=BigInt(p);for(let i=1;i<m;i++){t*=b;const t1=t-1n;P=P/gcd(P,t1)*t1;}
for(let j=1;j<m;j*=p)P*=b;
// binary pair recurrence with BigInt exponent
const R=pow(127n,BigInt(2*h),P);const r=(j)=>{if(!j)return [[1],[]];let [a,c]=r(j>>1n);c=f.add(c,f.times(a,c,k));a=f.times(a,a,k);return j&1n?[f.times(a,x,k),f.add(c,a)]:[a,c];};const x=f.rem([0,1],k);const S=r(R)[1],z=f.norm(S,k);check(z===f.resultant(k,S),'independent total norm');check(r(P)[0].join(',')==='1'&&r(P)[1].length===0,'certified geometric period');return z;};

const rows=[
 [2,564070,1,16], [3,355888,2,2943], [5,242932,1,68], [7,200926,1,68],
 [11,163053,1,975], [13,152433,3,2918], [17,138000,1,143], [19,132787,2,147],
 [23,124696,1,77], [29,116112,1,223], [31,113857,1,191], [37,108278,2,877],
 [41,105285,1,381], [43,103951,33,3643], [47,101550,4,632]
];
const prime=p=>p>=2&&!Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,i)=>i+2).some(i=>p%i===0);
check(prime(q),'wild prime');
const wanted={3:[1],13:[1,1,1,1,1,1],19:[1],37:[12,34]};
for(const [p,E,M,B0] of rows){
  check(prime(p),'table prime');
  const [e,m,v]=band(p);
  check(e===E&&m===M,'exact leading phase at '+p);
  const lo=p===2?3n*v/2n:BigInt(m)*v,hi=p===2?7n*v/4n:BigInt(m+1)*v;
  check(lo<n&&n<hi,'strict window');
  const B=BigInt(B0);
  check(B*(n-lo)>BigInt(p-1)*lo&&B*(hi-n)>BigInt(p-1)*n,'grid margin');
  if(p>2&&p<=41){
    const z=field(p).classify(m);
    check(z.ok&&z.rows.join(',')===(wanted[p]||[1]).join(','),'factorwise square at '+p);
  }
}
check(rows.map(r=>r[0]).join(',')===Array.from({length:46},(_,i)=>i+2).filter(prime).join(','),'no skipped prime');
check(pow(4n,21n,43n)===1n&&res(43,33)===4,'43 total square');
const exception=field(43).classify(33);
check(!exception.ok&&exception.rows.join(',')==='37'&&pow(37n,21n,43n)===42n,'43 conductor q nonsquare');
check(res(47,4)===35&&pow(35n,23n,47n)===46n,'47 total nonsquare');
check(rows.reduce((a,r)=>a*BigInt(r[3]),1n)===32854973381676693318786931082029363200n,'density denominator');
check(pow(43n,126n,127n)===1n&&pow(47n,126n,127n)===1n,'period saturation upper controls');
for(const [p,m] of [[43,33],[47,4]]) for(let j=1;j<m;j++) check(pow(BigInt(p),BigInt(j),127n)!==1n,'period coprime to 127');
console.log('PASS 15 exact phase windows; all conductor orbits through 41; rational units 4 mod 43 and 35 mod 47; the 43 first conductor is nonsquare');
