// Node.js, dependency-free exact modular arithmetic. See research/strategies/nineteen-adic-multiple-singular-bands.md.
function check(){
 const p=19,M=p**3, mod=(x,m)=>((x%m)+m)%m;
 function pow(a,e,m){let b=1;while(e){if(e%2)b=b*a%m;a=a*a%m;e=Math.floor(e/2)}return b}
 function inv(a,m){let b=m,u=1,v=0;while(b){const q=Math.floor(a/b);[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1)throw Error("nonunit");return mod(u,m)}
 function assert(x,msg){if(!x)throw Error(msg)}
 const data={5:{roots:[7,17],factors:[[12,1],[2,1],[1,-8,1]],zeros:{7:[1],17:[9]}},7:{roots:[16],factors:[[3,1],[4,1],[-1,8,3,-9,1]],zeros:{16:[12]}},8:{roots:[5],factors:[[6,1],[7,1],[-5,1],[-8,9,5,4,1]],zeros:{5:[]}},10:{roots:[9,11],factors:[[8,1],[-9,1],[-8,1],[-3,-5,1],[-9,0,1,-6,1]],zeros:{9:[1,4,15],11:[]}}};
 const deep={2:{'5,7,1':[],'5,17,9':[0,2,5],'7,16,12':[],'10,9,1':[],'10,9,4':[9],'10,9,15':[2,6]},3:{'5,7,1':[4,16],'5,17,9':[],'7,16,12':[5,14],'10,9,1':[13,16,18],'10,9,4':[14],'10,9,15':[14]}};
 const trim=a=>{a=a.map(x=>mod(x,p));while(a.length&&a[a.length-1]===0)a.pop();return a};
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)};
 function rem(a,b){a=trim(a);b=trim(b);while(a.length>=b.length){let t=a.length-b.length,c=a.at(-1)*inv(b.at(-1),p)%p;for(let j=0;j<b.length;j++)a[t+j]-=c*b[j];a=trim(a)}return a}
 function gcd(a,b){while(b.length)[a,b]=[b,rem(a,b)];return a}
 function xp(e,g){let a=[1],b=[0,1];while(e){if(e%2)a=rem(mul(a,b),g);b=rem(mul(b,b),g);e=Math.floor(e/2)}return a}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const minusX=a=>{a=[...a];a[1]=(a[1]||0)-1;return trim(a)};
 const cache=new Map;
 function pref(a){if(cache.has(a))return cache.get(a);let z=pow(a,p*p,M),h=[0],u=1;assert(pow(z,p,M)===z,"Teich");for(let j=1;j<=11*p*p;j++){u=u*z%M;h.push(mod(h[j-1]+(j%p?u*inv(j%M,M):0),M))}cache.set(a,h);return h}
 function val(m,a,r,t,e){let h=pref(a);return mod((e<3?p**e:0)+h[m]+p*h[m*p+r]+p*p*h[(m*p+r)*p+t],M)}
 function direct(n,a,e){let z=pow(a,p*p,M),u=1,b=p**e%M;for(let k=1;k<=n;k++){u=u*z%M;let j=k,v=0;while(j%p===0){j/=p;v++}if(e-v<3)b=mod(b+p**(e-v)*u*inv(j%M,M),M)}return b}
 let fact=0,tables=0,controls=0;
 for(const [ms,d] of Object.entries(data)){let m=+ms,prod=[1],linear=[];for(const g of d.factors){prod=mul(prod,g);let k=g.length-1;if(k===1){let a=mod(-g[0],p);if(pow(a,9,p)===1)linear.push(a)}else{assert(k===2||k===4,"odd nonlinear");assert(same(xp(p**k,g),[0,1]),"Frobenius");assert(gcd(g,minusX(xp(p**(k/2),g))).length===1,"irreducibility")}fact++}
 assert(same(prod,Array.from({length:m},(_,j)=>m*inv(j+1,p)%p)),"factorization");assert(same(linear.sort((a,b)=>a-b),[...d.roots].sort((a,b)=>a-b)),"linear list");
 for(const a of d.roots){for(let e of [2,3]){let zz=[];for(let r=0;r<p;r++){let ts=[];for(let t=0;t<p;t++){const v=val(m,a,r,t,e);assert(v%p===0,"singularity");if(v===0)ts.push(t);tables++}if(val(m,a,r,0,e)%p**2===0){zz.push(r);assert(same(ts,deep[e][`${m},${a},${r}`]),"deep digit table")}else assert(ts.length===0,"unexpected deep zero")}assert(same(zz,d.zeros[a]),"second digit table")}
 for(let n=m*p*p;n<(m+1)*p*p;n++){if(n%2===1&&n%9===0&&n%p!==0){let r=Math.floor(n/p)%p,t=n%p;assert(val(m,a,r,t,2)===direct(n,a,2),"direct e2");controls++}}
 for(let r of [...new Set([0,7,18,...d.zeros[a]])]){for(let t of [0,5,14,18]){let n=m*p**3+r*p*p+t*p;while(n%2===0||n%9!==0||n%p===0)n++;if(Math.floor(n/p)%p!==t)continue;assert(val(m,a,r,t,3)===direct(n,a,3),"direct e3");controls++}}
 }
 }
 // Verify explicit square witnesses, including a simultaneous quartic singularity.
 for(const [s,m] of [[3549,5],[225,7],[237,8],[5031,10],[20091,8]]){let n=s*s,e=0,q=1;while(q*p<=n){e++;q*=p}let r=Math.floor(n/(q/p))%p,t=Math.floor(n/(q/(p*p)))%p;assert(n%p!==0&&n%9===0&&Math.floor(n/q)===m,"example bands");let k=0;for(const a of data[m].roots){let v=val(m,a,r,t,e);assert(v!==0,"deep example");k+=v%p**2===0?2:1}assert(k%2===1,"example parity")}
 // The quartic root in band 8 has exact order 543 (3*181).
 const g=data[8].factors.at(-1);assert(same(xp(543,g),[1])&&!same(xp(181,g),[1])&&!same(xp(3,g),[1]),"quartic order");
 return {fact,tables,controls,examples:5};
}
console.log(check());
