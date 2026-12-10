'use strict';
const check=(a,s)=>{if(!a)throw Error(s);};
const m=a=>(a%7+7)%7;
const mul=([a,b],[c,d])=>[m(a*c-3*b*d),m(a*d+b*c+2*b*d)];
const add=([a,b],[c,d])=>[m(a+c),m(b+d)];
const pow=(a,e)=>{let z=[1,0];while(e){if(e%2)z=mul(z,a);a=mul(a,a);e=Math.floor(e/2);}return z;};
const norm=([a,b])=>m(a*a+2*a*b+3*b*b);
const bit=z=>{check(z!==0,'norm unit');return +[3,5,6].includes(z);};
const alpha=[0,1];
check(pow(alpha,24).join(',')==='6,0'&&pow(alpha,16).join(',')!=='1,0'&&pow(alpha,48).join(',')==='1,0','order 48');
const coords=e=>{
 let x=0,y=0,z=0,found=false;
 for(let d=0;d<4;d++)for(let s=0;s<2;s++)
  if(((s?15:1)*5**d)%16===e%16){x=s;y=d%2;z=(d>>1)&1;found=true;}
 check(found,'unique mod16 coordinates');
 const w=+(e%3===2);
 return {x,y,z,w};
};
const f=e=>{
 const {x,y,z,w}=coords(e);
 return (e%3===0?1+x+z:x+y+x*y+z+y*z+y*w)%2;
};
const S=[2,2];
for(let e=2;e<48;e++)S[e]=m(2*S[e-1]-3*S[e-2]);
for(let e=1;e<48;e+=2){
 const fromField=norm(add(pow(alpha,e),[6,0]));
 check(m(3**(e%6)-S[e]+1)===fromField,'trace norm recurrence');
 check(bit(fromField)===f(e),'exact ANF on each odd residue');
}
const divs=d=>{const a=[];for(let q=1;q*q<=d;q++)if(d%q===0){a.push(q);if(q*q!==d)a.push(d/q);}return a;};
const mu=n=>{let z=1;for(let q=2;q*q<=n;q++)if(n%q===0){n/=q;z=-z;if(n%q===0)return 0;}return n>1?-z:z;};
const factors=n=>{const a=[];for(let q=2;q*q<=n;q++)if(n%q===0){a.push(q);while(n%q===0)n/=q;}if(n>1)a.push(n);return a;};
const odd=d=>divs(d).reduce((z,k)=>z^(mu(k)===0?0:f(d/k)),0);
const invField=a=>pow(a,47);
const direct=d=>{
 let w=[1,0];for(const k of divs(d)){
  const c=mu(d/k),u=add(pow(alpha,k%48),[6,0]);
  if(c)w=mul(w,c>0?u:invField(u));
 }
 return norm(w);
};
const F=[[],[6,1]];
for(let d=2;d<=301;d++){
 let a=Array(d+1).fill(0);a[0]=6;a[d]=1;
 for(const q of divs(d).filter(q=>q<d).sort((x,y)=>x-y)){
  const b=F[q],z=Array(a.length-b.length+1).fill(0);
  for(let i=z.length-1;i>=0;i--){z[i]=a[i+b.length-1];for(let j=0;j<b.length;j++)a[i+j]=m(a[i+j]-z[i]*b[j]);}
  check(a.every(x=>x===0),'exact cyclotomic quotient');a=z;
 }
 F[d]=a;
 if(d%2){let v=[0,0];for(let j=a.length-1;j>=0;j--)v=add(mul(v,alpha),[a[j],0]);check(norm(v)===direct(d),'independent cyclotomic norm');}
}
let capTests=0;
const v3=n=>{let j=0;while(n%3===0){n/=3;j++;}return j;};
const y=q=>+(q%8===3||q%8===5);
for(let d=3;d<=30001;d+=2){
 const s=v3(d),ps=factors(d).filter(q=>q!==3),t=ps.length,F=odd(d);
 check(F===bit(direct(d)),'factorwise certificate');
 if(s>=2){
  const b=t>=2?0:t===1?y(ps[0]):+(s%2===0);
  check(F===b,'divisible-by-nine support formula');capTests++;
 }else if(t>=3){
  check(F===(t>3?0:ps.every(q=>y(q))?1:0),'sharp maximal-support signature');capTests++;
 }
}
const controls=[];
for(const [n,d] of [[859369225n,715],[6998159025n,2145]]){
 let p=1n;while(7n*p<=n)p*=7n;
 const k=1n<<BigInt(n.toString(2).length-1);
 const sqrt=n===859369225n?29315n:83655n;
 check(n===sqrt*sqrt&&n%BigInt(d)===0n&&n/p===3n&&6n*k<4n*n&&4n*n<7n*k,'actual band-3 Q3 square');
 check(odd(d)===1,'sharp actual factor');
 controls.push({n:String(n),d,representative:direct(d),leadingPower:String(p)});
}
console.log(JSON.stringify({oddResidues:24,cyclotomicComparisons:150,oddConductors:15000,capTests,controls}));

{

const m=x=>(x%7+7)%7;
const K=[5,6,4,3,1],D=4;
const step=v=>{const w=[0,...v];const c=w.pop();for(let i=0;i<D;i++)w[i]=m(w[i]-c*K[i]);return w;};
const N=(s)=>{
 let c=s,A=Array.from({length:D},()=>Array(D).fill(0));
 for(let j=0;j<D;j++){for(let i=0;i<D;i++)A[i][j]=c[i];c=step(c);}
 let z=1;for(let i=0;i<D;i++){
  let j=i;while(j<D&&!A[j][i])j++;if(j===D)return 0;
  if(j!==i){[A[i],A[j]]=[A[j],A[i]];z=m(-z);}z=m(z*A[i][i]);
  const b=[0,1,4,5,2,3,6][A[i][i]];
  for(let r=i+1;r<D;r++){const c=m(A[r][i]*b);for(let l=i;l<D;l++)A[r][l]=m(A[r][l]-c*A[i][l]);}
 }return z;
};
const a=[1,0,0,0],P=[a];for(let e=1;e<=2400;e++)P.push(step(P.at(-1)));
const pos=(v,p,b)=>{let u=1;for(let j=0;j<p;j++){if(u===v)return j;u=u*b%(p===8?32:p===20?25:5);}throw Error('log');};
const data={},bits=Array(2400).fill(null);
check(P[2400].join(',')==='1,0,0,0','band-5 period');
for(let e=1;e<2400;e+=2){
 let s=e%3?0:1,t=e%5?0:e%25?1:2;
 let x=0,j=0;for(let q=0;q<8;q++)for(let r=0;r<2;r++)if(((r?31:1)*5**q)%32===e%32){x=r;j=q;}
 let i=x+2*j,n=4,w=[1,1,2,4],k=-1;
 if(s===0){i|=(+(e%3===2))<<n;n++;w.push(1);}
 if(t<=1){
  const u=t===0?pos(e%25,20,2):pos(e/5%5,4,2);
  i|=(u%4)<<n;n+=2;w.push(1,2);
  if(t===0)k=u%5;
 }
 const key=[s,t,k].join(','),v=P[e].slice();v[0]=m(v[0]-1);const z=N(v);if(!z)throw Error('not a unit');
 if(!data[key])data[key]=[Array(1<<n),w];
 check(data[key][0][i]===undefined,'unique slice coordinate');
 data[key][0][i]=bits[e]=+[3,5,6].includes(z);
}
const expected={'0,0,0':[7,[14]],'1,0,2':[7,[14]],'0,1,-1':[7,[13,28,44]],'1,0,4':[6,[12]],'0,0,1':[8,[15,30,46]],'0,0,4':[8,[15,30,46]],'1,1,-1':[7,[14]],'0,0,3':[8,[15,30,46]],'0,2,-1':[3,[6]],'1,0,1':[7,[14]],'0,0,2':[8,[15,30,46]],'1,0,3':[5,[10]],'1,0,0':[7,[14]],'1,2,-1':[2,[4]]};
check(Object.keys(data).length===14,'complete band-5 slice count');
for(const [key,[v,w]] of Object.entries(data)){
 for(let i=0;i<v.length;i++)check(v[i]===0||v[i]===1,'incomplete bits');
 for(let b=1;b<v.length;b*=2)for(let i=0;i<v.length;i++)if(i&b)v[i]^=v[i^b];
 let max=0,top=[];
 for(let i=0;i<v.length;i++)if(v[i]){const k=w.reduce((s,z,j)=>s+(i&(1<<j)?z:0),0);if(k>max){max=k;top=[];}if(k===max)top.push(i);}
 check(JSON.stringify([max,top])===JSON.stringify(expected[key]),'exact band-5 weighted degree and top terms');
}

const sign5=d=>divs(d).reduce((s,k)=>mu(k)===0?s:s^bits[(d/k)%2400],0);
let checked=0;
for(let d=125;d<=200125;d+=250){
 const s=v3(d),ps=factors(d).filter(q=>q!==3&&q!==5),l=ps.length,b=sign5(d);
 if(s>=2){check(b===+(l===0),'high-5 and high-3 support');checked++;}
 else if(l>=2){check(b===(l===2&&ps.every(q=>y(q))?1:0),'high-5 sharp support');checked++;}
}
for(const d of [3**2*5**3,5**3*11*13,3**2*5**3*11,5**3*11*13*19])
 check(sign5(d)===(d===1125||d===17875?1:0),'sharp examples and adjoining factors');
const sharp=[];
for(const [n,s,d] of [[205205625n,14325n,1125],[3416120475625n,1848275n,17875]]){
 let p=1n;while(7n*p<=n)p*=7n;
 const k=1n<<BigInt(n.toString(2).length-1);
 check(n===s*s&&n%BigInt(d)===0n&&n/p===5n&&6n*k<4n*n&&4n*n<7n*k&&sign5(d)===1,'actual band-5 sharp example');
 sharp.push([String(n),d]);
}
console.log(JSON.stringify({oddBand5Residues:1200,band5Slices:Object.keys(data).length,highFiveAssertions:checked,sharp}));

}


{
 const m7=x=>(x%7+7)%7;
 const atOne=d=>{const ps=factors(d);return ps.length===1?ps[0]:1;};
 const pure7=d=>factors(d).length===1&&factors(d)[0]===7;
 const sixth=d=>pure7(d)?0:+[3,5,6].includes(atOne(d)%7);
 let direct=0;
 for(let d=3;d<=301;d+=2)if(!pure7(d)){
  let a=0,b=0,c=0;const q=F[d];
  for(let j=q.length-1;j>=0;j--){a=m7(a+q[j]);b=m7(3*b+q[j]);c=m7(5*c+q[j]);}
  const v=m7(a*b*b*c*c);check(v!==0&&+[3,5,6].includes(v)===sixth(d),'exact band-6 resultant bit');direct++;
 }
 const n=108241,S=329;let q=1;while(7*q<=n)q*=7;
 const k=65536;
 check(S*S===n&&n%49===0&&Math.floor(n/q)===6&&6*k<4*n&&4*n<7*k,'ramified band-6 Q3 control');
 const bits=divs(n).filter(d=>d>1&&sixth(d)).sort((a,b)=>a-b);
 check(bits.join(',')==='47,2209','two actual nonsquare factors cancel');
 console.log(JSON.stringify({band6Direct:direct,actualDegree:n,nontrivialFactors:bits}));
}
