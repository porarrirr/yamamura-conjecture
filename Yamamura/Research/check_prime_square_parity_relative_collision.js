// Deterministic finite arithmetic controls, not a proof of the ideal bridge.
function check() {
 let cases=0, strict=0;
 for (const [q,k] of [[3,1],[3,2],[3,3],[5,1],[5,2],[7,1]]) for(const rr of [1,q]) for(const f of [1,2,3]){
   const t=q/rr, width=k*t, g=f*rr;
   for(let am=0;am<2**k;am++)for(let bm=0;bm<2**width;bm++){
     const a=Array.from({length:k},(_,i)=>(am>>i)&1);
     const b=Array.from({length:k},(_,i)=>Array.from({length:t},(_,j)=>(bm>>(i*t+j))&1));
     const c=b.map(row=>(rr*row.reduce((s,v)=>s+v,0))%2);
     const A=a.reduce((s,v)=>s+v,0), B=b.flat().reduce((s,v)=>s+v,0), C=c.reduce((s,v)=>s+v,0);
     let direct=0,relative=0;
     for(let h=0;h<k*f;h++)for(let i=0;i<k;i++){
       const ai=a[(i+h)%k]; relative+=f*ai*c[i];
       for(const v of b[i])direct+=g*ai*v;
     }
     if(direct!==f*g*A*B||relative!==f*f*A*C||direct<relative||(direct-relative)%2!==0||relative%2!==((f*A)%2)*((g*B)%2))throw Error("parity mismatch");
     if(direct>relative)strict++;
     cases++;
   }
 }
 return {cases,strict};
}
console.log(check());
