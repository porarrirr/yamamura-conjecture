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

function oddRoots(r,M){
 let rs=[0],D=1;
 for(const [l,L] of factors(M)){const vals=[];for(let t=l===2?1:0;t<L;t+=l===2?2:1)if(mod(t*t-r,L)===0)vals.push(t);
  const inv = (()=>{let a=D,b=L,x=1,y=0;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}return mod(x,L)})();
  const next=[];for(const z of rs)for(const v of vals)next.push(z+D*mod((v-z)*inv,L));rs=next;D*=L;
 }
 return rs;
}
function halfScan(limit=14000){
 const sig={}, ferr=[], qualifying=[];
 let count=0,det=0;
 for(let p=7;p<limit;p+=2){
  if(p%16!==1&&p%16!==13)continue;
  if(factors(p)[0][0]!==p)continue;
  const pm=(x,y)=>mod(x*y,p), inv=x=>power(x,p-2,1,pm), ch=x=>{const c=power(mod(x,p),(p-1)/2,1,pm);return c===p-1?-1:c};
  const sg=p%16===1?1:-1,r=sg*(p+1)/2;
  const roots=[];for(let a=1;a<p;a++)if(mod(((3*a+4)*a+6)*a+12,p)===0)roots.push(a);
  for(const a of roots){
   const u=mod(4*inv(3)+a,p), v=mod(-4*inv(a),p), D=mod(u*u-4*v,p), C=mod(3*(1+a)*(a+4)*inv(a),p);
   assert(mod(6*inv(3)+a*u-v,p)===0,"synthetic division");
   const pattern=[ch(D),ch(v),ch(C)];
   if(p%16===1&&pattern.every(x=>x))sig[pattern.join(",")]??={p,a,D,v,C};
   if(pattern.join(",")!=="-1,-1,-1")continue;
   assert(roots.length===1,"unique root");
   const z=calc(p);assert(z&&z.a===a,"quadratic field");
   const S=p*p-1, b=mod(r,S),M=z.M;
   const rr=oddRoots(mod(r,M),M);
   const predicts=factors(gcd(M,p-1)).every(([l])=>sg>0||l===2||l%4===1);
   assert((rr.length>0)===predicts,"square-solvability");
   if(!rr.length){ferr.push([p,a,M]);continue}
   const full=oddRoots(b,S);
   const all=[];let P=1, min=null;
   for(let e=1;e<=9;e++){
    P*=p;if(5*P>4e15)break;
    const lo=Math.ceil(Math.sqrt(4*P)),hi=Math.floor(Math.sqrt(5*P-1));
    assert((lo-1)**2<4*P&&lo**2>=4*P&&hi**2<5*P&&(hi+1)**2>=5*P,"exact endpoints");
    for(const t of rr){let s=t+Math.ceil((lo-t)/M)*M;for(;s<=hi;s+=M){
     if(s%p===0)continue;
     const n=s*s,R=independent(z,n),target=pm(C,inv(sg>0?25:100));assert(R===target&&ch(R)===-1,"determinant");
     det++;if(!min)min=[e,n,s,R];if(hard(n)&&all.length<3)all.push([e,n,s,R]);
    }}
   }
   qualifying.push({p,a,u,v,C,A:z.A,B:z.B,M,sg,periodRoots:rr.length,fullRoots:full.length,min,all});
  }
 }
 return {sig,det,ferr,qualifying};
}

const ans=halfScan();
assert(ans.det===185&&ans.qualifying.length===24&&ans.ferr.length===26,"search totals");
const rank=[["-1,1,1",97,79],["1,-1,1",113,59],["1,1,-1",593,543]];
for(const [key,p,a] of rank)assert(ans.sig[key].p===p&&ans.sig[key].a===a,"density rank control");
for(const [p,n,R] of [[733,1659503169,33],[3217,437318979581929,2611]]){
 const z=ans.qualifying.find(x=>x.p===p);
 assert(z.all.some(row=>row[1]===n&&row[3]===R),"hard-quarter seed");
}
assert(ans.ferr.some(x=>x[0]===397&&x[2]===157608),"negative half exponent cannot be square");
console.log(JSON.stringify(ans,null,2));
