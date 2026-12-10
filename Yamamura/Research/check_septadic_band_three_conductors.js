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
