'use strict';
const assert = require('node:assert/strict');

// Exhaustive local image test, including all targets outside the image.
function imageTest(l, m) {
  const U = Array.from({length: m/2}, (_,i)=>2*i+1);
  const code = y => y.reduceRight((t,a)=>t*m+a,0);
  const prod = y => y.reduce((x,a)=>x*a%m,1);
  const squares = new Set(U.map(a=>a*a%m)), image=new Set(), y=[];
  function visit(f) {
    if (y.length===l) return f(y);
    for (const a of U) {y.push(a);visit(f);y.pop();}
  }
  visit(u=>image.add(code(u.map((a,i)=>a*u[(i+l-1)%l]%m))));
  let count=0;
  visit(v=>{assert.equal(image.has(code(v)),squares.has(prod(v)));count++});
  return count;
}
let checked=0;
for (const [l,m] of [[3,8],[5,8],[7,8],[3,16],[5,16],[3,32],[3,64]])
  checked+=imageTest(l,m);

function det3(M) {
  const [[a,b,c],[d,e,f],[g,h,i]]=M;
  return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
}
function prime(n) {
  if(n<2n)return false;
  for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;
  return true;
}
const p=31, H=[], cls=Array(p).fill(-1), C=[];
for (let h=1; !H.includes(h); h=2*h%p) H.push(h);
H.push(...H.map(h=>p-h));
for(let i=0,a=1;i<3;i++,a=3*a%p){
  C.push(H.map(h=>a*h%p));for(const z of C.at(-1)) assert.equal(cls[z],-1),cls[z]=i;
}
assert.equal(C.flat().length,30);
// eta_i eta_j = sum_k L[i][j][k] eta_k, with 1=-sum eta_k.
const L=C.map(A=>C.map(B=>{
  const z=Array(p).fill(0);
  for(const a of A)for(const b of B)z[(a+b)%p]++;
  return C.map(D=>{assert(D.every(d=>z[d]===z[D[0]]));return z[D[0]]-z[0];});
}));
const mod=x=>((x%8)+8)%8;
const hom=[];
for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++){
  const x=[a,b,c];
  if(mod(a+b+c)!==7)continue;
  if(L.every((row,i)=>row.every((v,j)=>mod(v.reduce((t,w,k)=>t+w*x[k],0))===mod(x[i]*x[j]))))hom.push(x);
}
assert.equal(hom.length,3);
const evalAt=(v,x)=>mod(v.reduce((s,a,i)=>s+a*x[i],0));
const sig=v=>[v[2],v[0],v[1]];
let found=new Map();
for(let i=0;i<16;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
  if(found.size===4)break;
  if (i===j && j===k) continue; // A rational element has cubic norm.
  const v=[i,j,k], w=sig(v);
  const Y=hom.map(x=>mod(evalAt(v,x)*evalAt(w,x)));
  if(!Y.every(y=>y===1||y===5))continue;
  const key=Y.join('');
  if(found.has(key))continue;
  // pi = sum v_i eta_i + A, where |eta_i| <= 10.
  for(let A=8*(1+Math.ceil(10*(i+j+k)/8));A<3000;A+=8){
    const c=v.map(z=>BigInt(z-A));
    const mat=L.map((_,h)=>L.map((_,l)=>c.reduce((t,z,a)=>t+z*BigInt(L[a][l][h]),0n)));
    const norm=det3(mat);
    if(norm%31n===0n || !prime(norm))continue;
    found.set(key,[v,A,norm.toString()]);break;
  }
}
assert.equal(found.size,4);
console.log({localTargets:checked,dyadicEmbeddings:hom,examples:Object.fromEntries(found)});
