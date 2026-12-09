// Standalone exact checks for the Mersenne-order character cut.
const stats = (function check(){
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 const mod=(x,p)=>((x%p)+p)%p;
 const pow=(a,e,p)=>{let r=1;while(e){if(e%2)r=r*a%p;a=a*a%p;e=Math.floor(e/2)}return r};
 const chi=(a,p)=>{let r=pow(mod(a,p),(p-1)/2,p);return r===p-1?-1:r};
 const prime=n=>{if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true};
 const divs=n=>{let a=[];for(let d=1;d*d<=n;d++)if(n%d===0){a.push(d);if(d*d!==n)a.push(n/d)}return a.sort((a,b)=>a-b)};
 const trim=a=>{while(a.length&&!a[a.length-1])a.pop();return a};
 const divrem=(a,b,p)=>{a=a.slice();const q=Array(Math.max(0,a.length-b.length+1)).fill(0), inv=pow(b[b.length-1],p-2,p);while(a.length>=b.length){let k=a.length-b.length,c=a[a.length-1]*inv%p;q[k]=c;for(let j=0;j<b.length;j++)a[j+k]=mod(a[j+k]-c*b[j],p);trim(a)}return [trim(q),a]};
 const resultant=(a,b,p)=>{a=trim(a.slice());b=trim(b.slice());let r=1;while(b.length>1){if(!a.length)return 0;let m=a.length-1,n=b.length-1;if(m<n){if(m*n%2)r=mod(-r,p);[a,b]=[b,a];continue}let c=divrem(a,b,p)[1];if(!c.length)return 0;if(m*n%2)r=mod(-r,p);r=r*pow(b[n],m-(c.length-1),p)%p;[a,b]=[b,c]}return b.length?r*pow(b[0],a.length-1,p)%p:0};
 function cyclo(d,p,cache){if(cache.has(d))return cache.get(d);let a=Array(d+1).fill(0);a[0]=p-1;a[d]=1;for(const t of divs(d)){if(t===d)break;const [b,c]=divrem(a,cyclo(t,p,cache),p);assert(!c.length,"exact cyclotomic division");a=b}cache.set(d,a);return a}
 function evalpoly(a,x,p){let r=0;for(let i=a.length-1;i>=0;i--)r=mod(r*x+a[i],p);return r}
 function band(n,p){let e=0,P=1;while(P*p<=n){P*=p;e++}return [e,P,Math.floor(n/P)]}
 function actualFold(n,p,d){const [e,P,m]=band(n,p);assert(e>=1&&m===2,"actual band");let a=Array(d).fill(0);for(let i=1;i<=n;i++){let j=i,v=0;while(j%p===0){j/=p;v++}if(v===e)a[i%d]=mod(a[i%d]+pow(j%p,p-2,p),p)}return trim(a)}
 let pairs=0,blocks=0,checks=0,ramified=0,negativeMixed=0;
 for(const [q,p] of [[3,7],[5,31],[7,127],[11,89],[13,8191],[17,131071],[19,524287]]){assert(prime(q)&&prime(p)&&pow(2,q,p)===1&&2%p!==1&&chi(3,p)===-1&&chi(2,p)===1,"detector");pairs++}
 for(const [n,q,p] of [[729,3,7],[2025,5,31],[35721,3,7],[35721,7,127]]){
  let cache=new Map(),chars=new Map();
  for(const d of divs(n)){if(d===1||d>2200)continue;const f=cyclo(d,p,cache),a=actualFold(n,p,d),R=resultant(f,a,p);assert(R!==0,"unit");
    let c=chi(R,p),pred=d%p===0?1:chi(evalpoly(f,mod(-2,p),p),p);assert(c===pred,`actual norm ${n},${d},${p}`);checks++;chars.set(d,c);
    if(d%p===0){assert(c===1,"ramified");ramified++}
    else if(d%q===0){let t=d,j=0;while(t%q===0){j++;t/=q}if(j>=2)assert(c===1,"higher q tower");if(t===1&&j===1)assert(c===-1,"pure q");}
  }
  for(const [d,c] of chars){if(d%p&&d%q&&chars.has(q*d)){assert(c===chars.get(q*d),"paired character");blocks++;if(c===-1)negativeMixed++}}
  if(divs(n).every(d=>d===1||chars.has(d))){let total=1;for(const c of chars.values())total*=c;assert(total===-1,"full character");}
 }
 let seeds=0;for(const [q,p,a,k,e] of [[3,7,4,12,4],[5,31,12,55,11],[7,127,45,252,36]]){let n=BigInt(q)**BigInt(2*a),D=2n**BigInt(k),P=BigInt(p)**BigInt(e);assert(3n*D<2n*n&&4n*n<7n*D&&2n*P<n&&n<3n*P,"strict hard seed");seeds++}
 return {pairs,checks,ramified,blocks,negativeMixed,seeds};
})();
console.log(JSON.stringify(stats));
