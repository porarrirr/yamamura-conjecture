
'use strict';
// Reader for the compact periodic band-two certificate. Node.js.
const C=require('./periodic_band_two_cover.json');
function need(x,l){if(!x)throw Error(l)}
function isprime(p){if(p<3||p%2!==1)return false;for(let t=3;t*t<=p;t+=2)if(p%t===0)return false;return true}
function isqrt(n){
 if(!n)return 0n;
 let r=1n<<BigInt(Math.ceil(n.toString(2).length/2));
 for(;;){const t=(r+n/r)>>1n;if(t>=r)return r;r=t}
}
function bounds(k){
 const A=(3n<<BigInt(k-1)),B=(7n<<BigInt(k-2));
 const lo=(isqrt(A-1n)+1n)|1n, h=isqrt(B-1n);
 return [Math.max(Number(lo),44000003),Number(h-(1n-(h&1n)))];
}
function pow(a,n,p){
 let y=1;for(;n>0;n=Math.floor(n/2),a=a*a%p)if(n%2)y=y*a%p;return y;
}
function strength(p){
 const Q=new Uint8Array(p-1);
 let x=1;
 for(let j=0;j<Q.length;j++,x=x*2%p){
   const r=(3*(1+x))%p;
   Q[j]=pow(r,(p-1)/2,p)===p-1?1:0;
 }
 const W=new Uint8Array((p-1)/2);
 for(let j=0;j<W.length;j++){const s=2*j+1;W[j]=Q[s*s%(p-1)]}
 return W;
}
function exactPow(b,e,m){let v=1n;for(;e;e>>=1n,b=b*b%m)if(e&1n)v=v*b%m;return v}
let total=0,primeCells=0,control=0;
for(const [ix,row] of C.entries()){
 const {k,lo,hi,pools}=row;
 need(k===50+ix,'contiguous k coverage');
 const [a,b]=bounds(k);
 need(a===lo&&b===hi&&lo%2===1&&hi%2===1,'exact hard endpoints');
 const lower=BigInt(lo)**2n,upper=BigInt(hi)**2n;
 const used=new Set();
 for(const pool of pools){
  const good=[];
  for(const p of pool){
   need(Number.isSafeInteger(p)&&p>=5&&p<60000&&isprime(p)&&!used.has(p),'prime or disjointness');
   used.add(p);const P=BigInt(p)**4n;
   need(2n*P<=lower&&upper<3n*P,'uniform band condition');
   good.push(strength(p));primeCells++;
  }
  const start=(lo-1)/2,end=(hi-1)/2,mid=Math.floor((start+end)/2);
  for(let i=start;i<=end;i++){
   let q=0;
   while(q<good.length&&!good[q][i%good[q].length])q++;
   if(q>=good.length)throw Error('uncovered root '+(2*i+1)+' in k='+k);
   if(i===start||i===end||i===mid){
    const p=BigInt(pool[q]),n=BigInt(2*i+1)**2n;
    const x=(3n*(exactPow(2n,n,p)+1n))%p;
    need(exactPow(x,(p-1n)/2n,p)===p-1n,'BigInt control');control++;
   }
  }
 }
 need(pools.length===2,'exactly two disjoint pools');
 total+=(hi-lo+2)/2;
}
console.log(JSON.stringify({hardScales:C.length,oddSquareRoots:total,certificatePrimeCells:primeCells,directBigIntControls:control}));
