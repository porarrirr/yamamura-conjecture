
'use strict';
const P_MAX=60000, sieve=new Uint8Array(P_MAX+1);sieve.fill(1,2);
for(let p=2;p*p<=P_MAX;p++)if(sieve[p])for(let j=p*p;j<=P_MAX;j+=p)sieve[j]=0;
const primes=Array.from(sieve.keys()).filter(i=>sieve[i]&&i>=5);
const ok=(v,l)=>{if(!v)throw Error(l)};
function rr(n,e){
 const E=BigInt(e);let l=0n,r=1n<<BigInt(Math.ceil(n.toString(2).length/e));
 if(r**E<=n)return r;
 while(r-l>1n){const t=(r+l)>>1n;if(t**E<=n)l=t;else r=t}return l;
}
function hardBlock(k){
 const a=3n<<(BigInt(k)-1n),b=7n<<(BigInt(k)-2n);
 let l=rr(a-1n,2)+1n;l|=1n;
 const H=rr(b-1n,2),r=H-((H&1n)?0n:1n);
 if(l<44000003n)l=44000003n;
 return [Number(l),Number(r)];
}
function primeWindow(l,h,e){
 const a=rr(BigInt(h)**2n/3n,e)+1n,b=rr(BigInt(l)**2n/2n,e);
 ok(b<=P_MAX,'sieve limit');
 return [Number(a),Number(b)];
}
const tables=new Map();
function tab(p){
 if(tables.has(p))return tables.get(p);
 const q=new Uint8Array(p),T=new Uint8Array(p-1);
 for(let a=1;a<p;a++)q[(a*a)%p]=1;
 let y=1;for(let a=0;a<p-1;a++,y=y*2%p){const x=(3*(y+1))%p;T[a]=x!==0&&q[x]===0?1:0}
 const V=new Uint8Array(p-1);
 for(let a=0;a<p-1;a++)V[a]=T[a*a%(p-1)];
 tables.set(p,V);return V;
}
function cover(l,h,e,g){
 const [a,b]=primeWindow(l,h,e);
 const candidates=primes.filter(p=>a<=p&&p<=b);
 const ps=candidates.filter((p,i)=>i%2===g).sort((p,q)=>{
   const u=tab(p),v=tab(q);
   // Count the signs only at odd residues, since p−1 is even.
   let s=0,t=0;for(let i=1;i<u.length;i+=2)s+=u[i];for(let i=1;i<v.length;i+=2)t+=v[i];
   return t/(q-1)-s/(p-1)||p-q;
 });
 const size=(h-l+2)/2,CH=131072,V=new Uint32Array(CH);
 let maxUsed=0,gap=0,first=null;
 for(let k=0;k<size;k+=CH){
   let z=Math.min(CH,size-k),j=0;
   for(let i=0;i<z;i++)V[i]=l+2*(k+i);
   for(;j<ps.length&&z;j++){
    const p=ps[j],u=tab(p),d=p-1;let w=0;
    for(let i=0;i<z;i++){const s=V[i];if(!u[s%d])V[w++]=s}
    z=w;
   }
   if(z&&first===null)first=V[0];
   gap+=z;maxUsed=Math.max(maxUsed,j);
 }
 return {e,a,b,total:ps.length,used:ps.slice(0,maxUsed),gap,first};
}
function generate(k0,k1){
 const out=[];
 for(let k=k0;k<=k1;k++){const [lo,hi]=hardBlock(k);out.push({k,lo,hi,n:(hi-lo+2)/2,rows:[cover(lo,hi,4,0),cover(lo,hi,4,1)]});tables.clear();}
 return out;
}

const cert=generate(50,62).map(r=>{
 ok(r.rows.every(x=>x.gap===0),'uncovered block');
 return {k:r.k,lo:r.lo,hi:r.hi,pools:r.rows.map(x=>x.used)};
});
console.log(JSON.stringify(cert,null,2));
