'use strict';
const cases=[{"n":21,"N":3,"p":31,"z":25,"digit":15,"square":false},{"n":147,"N":3,"p":223,"z":183,"digit":61,"square":false},{"n":441,"N":49,"p":491,"z":176,"digit":29,"square":true},{"n":567,"N":7,"p":617,"z":420,"digit":360,"square":false},{"n":63,"N":7,"p":2381,"z":1944,"digit":1096,"square":false},{"n":1701,"N":243,"p":2917,"z":1548,"digit":2695,"square":false},{"n":189,"N":27,"p":2971,"z":1767,"digit":415,"square":false},{"n":567,"N":7,"p":6581,"z":5758,"digit":1179,"square":false},{"n":1029,"N":3,"p":9721,"z":7796,"digit":6261,"square":false},{"n":147,"N":49,"p":18719,"z":8304,"digit":7893,"square":false},{"n":63,"N":7,"p":23003,"z":18887,"digit":4666,"square":false},{"n":189,"N":27,"p":26893,"z":24854,"digit":15137,"square":false},{"n":3969,"N":81,"p":64153,"z":13917,"digit":56756,"square":true}];
const check=(v,s)=>{if(!v)throw Error(s);};
const mod=(x,p)=>(x%p+p)%p;
const pow=(a,e,p)=>{let b=1;while(e){if(e%2)b=b*a%p;a=a*a%p;e=Math.floor(e/2);}return b;};
const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};
const rm=(a,b,p)=>{
 a=a.slice();const iv=pow(b.at(-1),p-2,p);
 while(a.length>=b.length){let j=a.length-b.length,w=a.at(-1)*iv%p;
 for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-w*b[i],p);trim(a);}
 return a;
};
const gcd=(a,b,p)=>{while(b.length)[a,b]=[b,rm(a,b,p)];const z=pow(a.at(-1),p-2,p);return a.map(x=>x*z%p);};
const add=(a,b,k,p)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)+k*(b[i]??0),p)));
const mul=(a,b,p)=>{
 if(!a.length||!b.length)return [];
 const c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));
 return trim(c.map(x=>mod(x,p)));
};
const quotient=(a,b,p)=>{
 a=a.slice();const z=Array(Math.max(0,a.length-b.length+1)).fill(0),iv=pow(b.at(-1),p-2,p);
 while(a.length>=b.length){let j=a.length-b.length,w=a.at(-1)*iv%p;z[j]=w;
 for(let i=0;i<b.length;i++)a[i+j]=mod(a[i+j]-w*b[i],p);trim(a);}
 check(!a.length,"exact quotient");return trim(z);
};
const rpow=(x,e,F,p)=>{
 let b=[1];while(e){if(e%2)b=rm(mul(b,x,p),F,p);e=Math.floor(e/2);if(e)x=rm(mul(x,x,p),F,p);}return b;
};
const ff=(H,p)=>{
 let h=H.slice(),x=[0,1],d=1,count=[];
 while(h.length>1){
  check(d<H.length,"finite factor degree sieve");
  x=rpow(x,p,H,p);const g=gcd(h,add(x,[0,1],-1,p),p);
  check((g.length-1)%d===0,"exact distinct-degree count");
  if(g.length>1){count.push([d,(g.length-1)/d]);h=quotient(h,g,p);}d++;
 }
 return count;
};
const actual=(n,p)=>{
 let N=n;if(p%3!==1)while(N%3===0)N/=3;
 if(![1,2,4].includes(p%7))while(N%7===0)N/=7;
 const A=[1,...Array.from({length:n},(_,i)=>pow(i+1,p-2,p))];
 const G=Array(n).fill(1),GN=Array(N).fill(1);
 const all=gcd(G,rm(A,G,p),p),ret=gcd(GN,rm(A,GN,p),p),omit=quotient(all,ret,p);
 const degrees=ff(omit,p),keep=ff(ret,p);
 check(degrees.every(([e])=>e%2===0)&&keep.every(([e])=>e%2===1),"odd/even actual orbit split");
 return {N,ret,keep,degrees,allDegree:all.length-1};
};
const v2=(n,p,z)=>{
 const P=BigInt(p),M=P*P,Z=BigInt(z);let w=0n;
 for(let j=n;j>=1;j--){const d=BigInt(pow(j,p-2,p)),iv=d*(2n-BigInt(j)*d)%M;w=Z*(w+iv)%M;}
 w=((w+1n)%M+M)%M;check(w%P===0n&&w!==0n,"actual depth one");return Number(w/P);
};
const out=[];
for(const {n,N,p,z,digit,square} of cases){
 const t=actual(n,p);
 check(t.N===N&&t.ret.length===2&&t.ret[0]===p-z&&v2(n,p,z)===digit,"independent projected witness");
 out.push({n,N,p,z,digit,square,allDegree:t.allDegree,omitted:t.degrees});
}
const omittedControl=actual(21,41);
check(omittedControl.N===1&&omittedControl.ret.length===1&&omittedControl.allDegree===2&&JSON.stringify(omittedControl.degrees)==="[[2,1]]","known real even orbit dropped");
const negatives=[];
for(const [n,p] of [[21,41],[21,23],[63,67],[63,71],[147,149],[189,191],[441,443],[441,457],[441,463]]){
 const t=actual(n,p);negatives.push([n,p,t.N,t.ret.length-1,t.allDegree]);
}
console.log({out,negatives,actualOmitted:out.filter(x=>x.omitted.length)});
