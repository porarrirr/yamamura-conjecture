'use strict';
const assert=require('node:assert/strict');
const mod=(x,p)=>((x%p)+p)%p;
function pow(a,n,p){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2)}return r}
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true}
function trim(a){while(a.length&&!a.at(-1))a.pop();return a}
function rem(a,b,p){if(!b.length)throw Error('zero divisor');a=a.slice();const inv=pow(b.at(-1),p-2,p);
  for(let i=a.length-b.length;i>=0;i--){const c=a[i+b.length-1]*inv%p;
    if(c)for(let j=0;j<b.length;j++)a[i+j]=mod(a[i+j]-c*b[j],p);}
  return trim(a)}
function gcd(a,b,p){while(b.length)[a,b]=[b,rem(a,b,p)];let z=pow(a.at(-1),p-2,p);return a.map(x=>x*z%p)}
function res(a,b,p){
  if(!a.length||!b.length)return a.length===1||b.length===1?1:0;
  if(a.length===1)return pow(a[0],b.length-1,p);
  if(b.length===1)return pow(b[0],a.length-1,p);
  if(a.length<b.length)return mod(((a.length-1)*(b.length-1)%2?-1:1)*res(b,a,p),p);
  const r=rem(a,b,p);if(!r.length)return 0;
  return mod(((a.length-1)*(b.length-1)%2?-1:1)*pow(b.at(-1),a.length-r.length,p)*res(b,r,p),p)
}
function mul(a,b,p){if(!a.length||!b.length)return [];const r=Array(a.length+b.length-1).fill(0);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=(r[i+j]+a[i]*b[j])%p;
 return trim(r)}
function ppow(a,k,f,p){let r=[1];while(k){if(k%2)r=rem(mul(r,a,p),f,p);a=rem(mul(a,a,p),f,p);k=Math.floor(k/2)}return r}
function compose(a,z,f,p){let r=[];for(let i=a.length-1;i>=0;i--){r=rem(mul(r,z,p),f,p);r[0]=((r[0]||0)+a[i])%p;trim(r);}return r;}
function polyAtPower(a,k){const z=Array((a.length-1)*k+1).fill(0);a.forEach((v,i)=>z[i*k]=v);return z}
function ch(a,p){return a===0?0:pow(a,(p-1)/2,p)===1?1:-1}
function row(q,k,p) {
  const n=q**k,delta=q%4===1?q:-q;
  let P=p;while(P*p<=n)P*=p;
  const m=Math.floor(n/P);
  assert(p!==q&&m<p);
  const t=Array.from({length:p},(_,i)=>i).find(x=>x*x%p===mod(delta,p));
  if(!t)throw Error('not split');
  const w=[];
  for(const u of [t,p-t]){
    const G=[mod(-u,p),...Array.from({length:q-1},(_,i)=>mod(ch(i+1,q),p))];
    const W=gcd(Array(q).fill(1),G,p);assert.equal(W.length,(q+1)/2);w.push(W)
  }
  let K=Array.from({length:m},(_,i)=>m*pow(i+1,p-2,p)%p); // monic K_m
  let z=rem([0,1],K,p),column=[1,1];
  for(let j=1;j<=k;j++){
    for(let j0=0;j0<2;j0++)column[j0]=column[j0]*res(K,compose(w[j0],z,K,p),p)%p;
    z=ppow(z,q,K,p);
  }
  return {m,P,w,column};
}
function direct(q,k,p,{P,w}) {
  const n=q**k,F=[0]; // true p^e F coefficient modulo p
  for(let j=1;j<=n;j++){
    let a=j,v=1;while(a%p===0){a/=p;v*=p}
    F.push(v===P?pow(a,p-2,p):0)
  }
  const r=[1,1];for(let j=1;j<=k;j++)
    for(let i=0;i<2;i++)r[i]=r[i]*res(polyAtPower(w[i],q**(j-1)),F,p)%p;
  return r.map(a=>ch(a,p))
}
let controls=0,high=0,bothMinus=[],oneUnit=[],opposite=[],n49=[];
for(const [q,k] of [[3,2],[3,4],[5,2],[7,2],[11,2],[13,2],[17,2],[41,2]]){
  const n=q**k,delta=q%4===1?q:-q;
  for(let p=3;p<=n;p+=2){
    if(!prime(p)||p===q||ch(mod(delta,p),p)!==1)continue;
    const a=row(q,k,p),x=a.column.map(v=>ch(v,p));
    assert.equal(JSON.stringify(x),JSON.stringify(direct(q,k,p,a)));
    controls++;if(a.P!==p)high++;
    if(n===49&&x[0]*x[1]!==-1&&(x[0]||x[1]))n49.push({p,m:a.m,sign:x[0]||x[1]});
    if(a.m!==1&&x[0]===-1&&x[1]===-1)bothMinus.push([n,p,a.m]);
    if((x[0]===0)!==(x[1]===0))oneUnit.push([n,p,a.m,x]);
    if(x[0]*x[1]===-1)opposite.push([n,p,a.m]);
  }
}
console.log({controls,high,bothMinus:bothMinus.length,examples:bothMinus.slice(0,12),oneUnit,opposite:opposite.length});

// The 49 control: compare Band 1 with all coherent rows, deliberately
// withholding any rows with opposite signs, and retaining nonsquarefree D.
function screen(rows,B){
  let count=0,first=null;
  for(let D=1;D<=B;D+=2){
    if(D%7===0)continue;
    const eps=D%4===3?1:-1;
    if(ch(D%7,7)*(D%4===3?-1:1)!==-1)continue;
    if(rows.every(r=>ch(mod(eps*D,r.p),r.p)===r.sign)){count++;if(first===null)first=D}
  }
  return [count,first];
}
const low=screen(n49.filter(r=>r.m===1),100000);
const all=screen(n49,100000);
assert.equal(controls,201);assert.equal(high,9);
assert.equal(bothMinus.length,16);assert.equal(oneUnit.length,2);assert.equal(opposite.length,54);
assert.equal(low[1],33);
console.log({n49,low,all});
