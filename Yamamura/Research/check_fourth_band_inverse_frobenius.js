"use strict";
function assert(b,m){if(!b)throw Error(m)}
const mod=(x,p)=>((x%p)+p)%p;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function factors(a){const z=[];for(let l=2;l*l<=a;l++)if(a%l===0){let t=1;while(a%l===0){a/=l;t*=l}z.push([l,t])}if(a>1)z.push([a,a]);return z}
function power(a,k,one,mul){let b=one;while(k){if(k%2)b=mul(b,a);k=Math.floor(k/2);if(k)a=mul(a,a)}return b}
function ord(a,M,one,mul,eq){let o=M;for(const [l] of factors(M))while(o%l===0&&eq(power(a,o/l,one,mul),one))o/=l;return o}
function calc(p){
 const f=x=>mod(((3*x+4)*x+6)*x+12,p);
 const roots=[];for(let x=0;x<p;x++)if(f(x)===0)roots.push(x);
 if(roots.length!==1)return;
 const one=[1,0],X=[0,1],a=roots[0], inv3=power(3,p-2,1,(x,y)=>mod(x*y,p));
 const u=mod(4*inv3+a,p), v=mod(6*inv3+a*u,p);
 if(mod(a*v+4,p)!==0)throw Error("factorization");
 if(mod(a*a+u*a+v,p)===0)return;
 const mul=([x,y],[z,w])=>[mod(x*z-y*w*v,p),mod(y*z+x*w-y*w*u,p)];
 const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 const pm=(x,y)=>mod(x*y,p);
 const ch=x=>power(x,(p-1)/2,1,pm);
 if(ch(v)!==p-1)return;
 const B=ord(X,p*p-1,one,mul,eq),A=ord(a,p-1,1,pm,(x,y)=>x===y);
 const M=A*B/gcd(A,B);
 const elig=p%8===7&&gcd(A,B)<=2&&factors(B).every(([l])=>l===2||p%l!==1||l%4===1);
 return {p,a,u,v,A,B,M,elig,mul,ch};
}
function find(c){const {p,A,B,M}=c;for(let s=1;s<2*M;s+=2)if(mod(s*s-1,A)===0&&mod(s*s+p,B)===0&&s%p!==0)return s}
function independent(c,n) {
 const {p}=c, mul=(P,Q)=>{const Z=Array(5).fill(0);for(let i=0;i<3;i++)for(let j=0;j<3;j++)Z[i+j]=mod(Z[i+j]+P[i]*Q[j],p);const inv3=power(3,p-2,1,(x,y)=>mod(x*y,p));for(let j=4;j>=3;j--)for(let i=0;i<3;i++)Z[j-3+i]=mod(Z[j-3+i]-Z[j]*[12,6,4][i]*inv3,p);return Z.slice(0,3)};
 const one=[1,0,0],z=[0,1,0],add=(x,y)=>x.map((t,i)=>mod(t+y[i],p));
 function gp(k){if(!k)return [one,[0,0,0]];const [v,w]=gp(Math.floor(k/2));const t=mul(v,v),h=add(w,mul(v,w));return k%2?[mul(t,z),add(h,t)]:[t,h]}
 const G=gp(n)[1],C=[G,mul(G,z),mul(G,[0,0,1])];
 const [[d,e,f],[g,h,i],[j,k,l]]=C;
 return mod(d*(h*l-i*k)-g*(e*l-f*k)+j*(e*i-f*h),p);
}
function hard(n){const q=2**Math.floor(Math.log2(n));return 2*n>=3*q&&4*n<7*q}
function scan2(limit=30000){
 const out=[];let matrices=0, test=0, possible=0;
 for(let p=7;p<limit;p+=8){if(factors(p)[0][0]!==p)continue;const c=calc(p);if(!c)continue;
 const {A,B,v,a,ch}=c, g=gcd(A,B);
 if(factors(gcd(p-1,B)).some(([l])=>l!==2&&l%4===3))continue;
 possible++;
 const pm=(x,y)=>mod(x*y,p), inv=power(1-a,p-2,1,pm), ag=factors(A);
 const rr=[];for(let r=0;r<A;r++)if(mod(r+p,g)===0 && ag.every(([l,L])=>{for(let t=0;t<L;t++)if(mod(t*t-r,L)===0)return true;return false})) {
 const lin=pm(mod(1-power(a,r,1,pm),p),inv);rr.push([r,ch(lin)]);
 }
 if(!rr.some(x=>x[1]===1))continue;
 const sel=new Set(rr.filter(x=>x[1]===1).map(x=>x[0]));
 const bf=factors(B), ls=[];
 for(const [l,L] of bf){const z=[];for(let t=l===2?1:0;t<L;t+=l===2?2:1)if(mod(t*t+p,L)===0)z.push(t);ls.push([L,z]);}
 let sc=[0],D=1;for(const [L,z] of ls){const t=[];for(const y of sc)for(const i of z){let x=y;while(x%L!==i)x+=D;t.push(x)}sc=t;D*=L}
 const step=B*A/g, roots=new Set();for(let t of sc)for(;t<step;t+=B)if(sel.has(mod(t*t,A)))roots.add(t);
 if(!roots.size)throw Error("CRT sufficiency");
 let examples=[];
 let P=1;let count=0;
 for(let e=1;e<=8;e++){P*=p;if(5*P>4e15)break;
 const bot=Math.ceil(Math.sqrt(4*P)), top=Math.floor(Math.sqrt(5*P-1));
 assert((bot-1)**2<4*P&&bot**2>=4*P&&top**2<5*P&&(top+1)**2>=5*P,'exact band endpoints');
 for(const t of roots){let s=t+Math.ceil((bot-t)/step)*step;if(s%2===0)s+=step%2?step:0;for(;s<=top;s+=step%2?2*step:step){if(s%2===0||s%p===0)continue;
 const n=s*s,R=independent(c,n);assert(ch(R)===p-1,"fourth band determinant");
 matrices++;count++;if(hard(n)&&examples.length<3)examples.push([e,s,n,R]);
 }}}
 out.push({p,A,B,v,a,g,rr,step,roots:[...roots].slice(0,12),rootcount:roots.size,count,examples});
 }
 return {possible,matrices,out};
}
function replay(){
 const res=scan2();
 assert(res.possible===22&&res.out.length===16&&res.matrices===215,"scan totals");
 for(const [p,A,B,v,n,R,rootcount] of [[1231,615,45920,87,6932689,1062,64],[5647,2823,10629536,2564,885663563409,5071,48]]){
  const c=calc(p), row=res.out.find(x=>x.p===p);
  assert(c.A===A&&c.B===B&&c.v===v&&A%3===0&&B%8===0,"root-order and pure sign obstruction");
  assert(row.rootcount===rootcount&&hard(n)&&independent(c,n)===R&&row.examples.some(x=>x[2]===n&&x[3]===R),"hard-quarter certificate");
  assert(c.ch(R)===p-1,"character");
 }
 return res;
}
console.log(JSON.stringify(replay(),null,2));
