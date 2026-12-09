"use strict";
// Exact BigInt certificate; no external dependencies. Run with Node.js.
const replay = function replay(){
"use strict";
const assert=(v,msg)=>{if(!v)throw Error(msg)};
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const mod=(a,p)=>(a%p+p)%p;
function pow(a,e,p){let r=1n;a=mod(a,p);while(e){if(e&1n)r=r*a%p;a=a*a%p;e>>=1n}return r}
const certText=`
683 5 2 11 31
152204631679 6 2 3:2 11:2 37 1888723
1888723 2 2 3:2 11 9539
9539 2 2 19 251
251 6 2 5:3
442897882861745106867905569451 6 2 5:2 11 13 491 168427577 749036307444289
491 2 2 5 7:2
168427577 3 2:3 2423 8689
2423 5 2 7 173
173 2 2:2 43
8689 13 2:4 3 181
181 2 2:2 3:2 5
749036307444289 11 2:6 3 38239 102022301
38239 13 2 3 6373
6373 2 2:2 3:3 59
102022301 2 2:2 5:2 1020223
1020223 3 2 3:3 7 2699
2699 2 2 19 71
863 5 2 431
431 7 2 5 43
120602994207489750269 2 2:2 13 19 177463067 687849083
177463067 2 2 11 157 191 269
157 5 2:2 3 13
191 19 2 5 19
269 2 2:2 67
687849083 2 2 343924541
343924541 2 2:2 5 31 113 4909
113 3 2:4 7
4909 6 2:2 3 409
409 21 2:3 3 17
6365982112156308702055978897082463626751332069 2 2:2 13 122422732926082859654922671097739685129833309
122422732926082859654922671097739685129833309 2 2:2 3:3 599 1892393695141329061629299930404681956499
599 7 2 13 23
1892393695141329061629299930404681956499 3 2 3 368005755024041 857048958839290967751563
368005755024041 3 2:3 5 7 107 179 521 131711
107 2 2 53
179 2 2 89
521 3 2:3 5 13
131711 13 2 5 13171
13171 11 2 3 5 439
439 15 2 3 73
857048958839290967751563 2 2 11 61 171615817 3721309602883
171615817 10 2:3 3:2 17 149 941
149 2 2:2 37
941 2 2:2 5 47
3721309602883 11 2 3 659 941150633
659 2 2 7 47
941150633 3 2:3 43 1109 2467
1109 2 2:2 277
277 5 2:2 3 23
2467 2 2 3:2 137
137 3 2:3 17
919 7 2 3:3 17
241 7 2:4 3 5
81701 2 2:2 5:2 19 43
58507483 2 2 3 11 67 101 131
101 2 2:2 5:2
131 2 2 5 13
5384925781 22 2:2 3 5 13 17 227 1789
227 2 2 113
1789 6 2:2 3 149
2545023458820071 13 2 5 6163 41295204589
6163 3 2 3 13 79
41295204589 2 2:2 3 11 29 569 18959
569 3 2:3 71
18959 13 2 9479
9479 7 2 7 677
677 2 2:2 13:2
2720190787416872436200766005701 10 2:2 3:2 5:2 439 541425401519 2129507 5971379
541425401519 7 2 41 47 349 383 1051
349 2 2:2 3 29
383 5 2 191
1051 7 2 3 5:2 7
2129507 2 2 1064753
1064753 3 2:4 13 5119
5119 3 2 3 853
853 2 2:2 3 71
5971379 2 2 7 426527
426527 5 2 213263
213263 5 2 7 15233
15233 3 2:7 7 17
41233 5 2:4 3 859
859 2 2 3 11 13
`;
const parseFactors=s=>s.trim().split(/\s+/).map(t=>{let [q,e="1"]=t.split(":");return [BigInt(q),BigInt(e)]});
const certs=new Map(certText.trim().split("\n").map(line=>{let [p,a,...rest]=line.trim().split(/\s+/);return [BigInt(p),[BigInt(a),parseFactors(rest.join(" "))]]}));
const proved=new Set();
function prime(p){
 if(proved.has(p))return;
 assert(p>=2n,"prime bound");
 if(p<=100n){for(let j=2n;j*j<=p;j++)assert(p%j!==0n,"trial composite");}
 else {assert(certs.has(p),"missing certificate "+p);const [a,fs]=certs.get(p);let z=1n;
 for(const [q,e] of fs){assert(q<p&&e>0n,"recursive bound");prime(q);z*=q**e;assert(gcd(pow(a,(p-1n)/q,p)-1n,p)===1n,"Lucas gcd "+p);}
 assert(z===p-1n&&pow(a,p-1n,p)===1n,"Lucas product "+p);}
 proved.add(p);
}
function det(A){A=A.map(r=>r.slice());let sign=1n,last=1n;const n=A.length;
 for(let k=0;k<n-1;k++){let j=k;while(j<n&&A[j][k]===0n)j++;if(j===n)return 0n;if(j!==k){[A[j],A[k]]=[A[k],A[j]];sign=-sign}
 const v=A[k][k];for(let i=k+1;i<n;i++){for(let j=k+1;j<n;j++){const t=A[i][j]*v-A[i][k]*A[k][j];assert(t%last===0n,"Bareiss");A[i][j]=t/last;}A[i][k]=0n;}last=v;}
 return sign*A[n-1][n-1];}
function detmod(A,p){A=A.map(r=>r.map(x=>mod(x,p)));let out=1n;for(let k=0;k<A.length;k++){let j=k;while(j<A.length&&A[j][k]===0n)j++;if(j===A.length)return 0n;if(j!==k){[A[j],A[k]]=[A[k],A[j]];out=-out}const v=A[k][k];out=mod(out*v,p);const iv=pow(v,p-2n,p);for(let i=k+1;i<A.length;i++){const t=A[i][k]*iv%p;if(t)for(let l=k;l<A.length;l++)A[i][l]=mod(A[i][l]-t*A[k][l],p);}}return mod(out,p)}
function ring(mon,p=0n){const d=mon.length-1;assert(mon[d]===1n,"monic");const norm=x=>p?mod(x,p):x;const zero=()=>Array(d).fill(0n);function reduce(a){a=a.slice();while(a.length<d)a.push(0n);for(let i=a.length-1;i>=d;i--){let t=norm(a[i]);for(let j=0;j<d;j++)a[i-d+j]=norm(a[i-d+j]-t*mon[j]);}return a.slice(0,d).map(norm)}
 function add(a,b){return a.map((v,i)=>norm(v+b[i]))}
 function mul(a,b){let c=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]+=a[i]*b[j];return reduce(c)}
 function matrix(a){let cols=[];let v=a;let x=reduce([0n,1n]);for(let j=0;j<d;j++){cols.push(v);v=mul(v,x)}return Array.from({length:d},(_,i)=>cols.map(c=>c[i]))}
 function geom(n){let a=reduce([1n]),b=zero(),c=reduce([0n,1n]),d0=reduce([1n]);while(n){if(n&1n){b=add(b,mul(a,d0));a=mul(a,c)}d0=add(d0,mul(c,d0));c=mul(c,c);n>>=1n}return b}
 return {reduce,matrix,geom};}
const data=[
 [11,"683 152204631679 442897882861745106867905569451","97 863"],
 [13,"120602994207489750269 6365982112156308702055978897082463626751332069","29 43 919"],
 [15,"19 31 61:2 241 81701 58507483 5384925781 2545023458820071 2720190787416872436200766005701","29 41233"]
];
const wText=`
11 3 5 1 1 3
11 7 5 3 1 2
11 11 13 9 7 2
11 683 5 2 1 3
11 863 5 3 1 3
11 152204631679 3 1 1 2
11 442897882861745106867905569451 23 5 1 22
13 5 19 3 1 8
13 13 7 3 3 3
13 29 3 1 1 2
13 120602994207489750269 3 1 1 2
13 6365982112156308702055978897082463626751332069 3 1 1 2
15 3 23 1 1 22
15 7 23 4 17 14
15 11 7 3 6 3
15 19 23 12 11 7
15 31 7 1 1 3
15 58507483 23 5 14 19
15 2545023458820071 7 3 2 3`;
const ws=new Map(wText.trim().split("\n").map(l=>{let [m,q,p,b,r,u]=l.split(" ").map(BigInt);return [`${m}:${q}`,[p,b,r,u]]}));
let controls=0,rows=[];
function witness(n,p){
 prime(p);assert(n%p!==0n&&p>2n&&n%4n===1n,"witness assumptions");
 let pe=1n;while(pe*p<=n)pe*=p;assert(pe>1n,"positive exponent");
 const b=n/pe;assert(b<p,"band");const H=[0n];for(let k=1n;k<=b;k++)H.push(pow(k,p-2n,p));
 const lc=H[H.length-1], inv=pow(lc,p-2n,p);
 const A=ring(H.map(v=>v*inv%p),p);
 const r=detmod(A.matrix(A.geom(n)),p)*pow(lc,n-1n,p)%p;
 // Independent direct normalized resultant in degree n-1 for small cases.
 if(n<=169n){
 const G=ring(Array(Number(n)).fill(1n),p),B=Array(Number(n)+1).fill(0n);
 for(let k=1n;k<=n;k++){let t=k;while(t%p===0n)t/=p;if(k%pe===0n)B[Number(k)]=pow(t,p-2n,p);}
 assert(detmod(G.matrix(G.reduce(B)),p)===r,"direct control");controls++;
 }
 const u=n*r%p;assert(pow(u,(p-1n)/2n,p)===p-1n,"nonresidue");return [b,r,u];
}
const factorProduct=fs=>fs.reduce((a,[q,e])=>{prime(q);return a*q**e},1n);
for(const [m,fx,fy] of data){
 let L=1n;for(let j=1n;j<=BigInt(m);j++)L=L*j/gcd(L,j);
 const H=[0n];for(let j=1n;j<=BigInt(m);j++)H.push(L/j);
 const G=ring(Array(m).fill(1n));const D=det(G.matrix(G.reduce(H))),den=L**BigInt(m-1),Y=H.reduce((a,b)=>a+b,0n);
 const xf=parseFactors(fx),yf=parseFactors(fy);
 assert(D>0n&&D/gcd(D,den)===factorProduct(xf),"X numerator");
 assert(Y/gcd(Y,L)===factorProduct(yf),"Y numerator");
 const qs=new Set([...xf,...yf].map(([q])=>q));
 for(let q=2n;q<=BigInt(m);q++){let ok=true;for(let j=2n;j*j<=q;j++)if(q%j===0n)ok=false;if(ok)qs.add(q)}
 for(const q of qs){const n=BigInt(m)*q;if(n%4n!==1n)continue;const key=`${m}:${q}`;assert(ws.has(key),"missing witness "+key);const [p,b,r,u]=ws.get(key);const actual=witness(n,p);assert(actual.every((v,i)=>v===[b,r,u][i]),"witness mismatch "+key);rows.push([m,String(q),String(p),String(b),String(r),String(u)]);ws.delete(key)}
}
assert(ws.size===0,"unused witnesses");
return {certifiedPrimes:proved.size,recursiveCertificates:[...proved].filter(p=>p>100n).length,rows,independentDirectControls:controls};
};
console.log(JSON.stringify(replay(), null, 2));
