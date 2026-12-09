// Standalone Node.js exact modular replay; no dependencies.
function replay(){
 const p=23,mod=(x,q=p)=>((x%q)+q)%q;
 function pow(a,k,q){let v=1;while(k){if(k%2)v=v*a%q;a=a*a%q;k=Math.floor(k/2)}return v}
 function inv(a,q=p){let x=q,y=mod(a,q),u=0,v=1;while(y){let k=Math.floor(x/y);[x,y]=[y,x-k*y];[u,v]=[v,u-k*v]}if(x!==1)throw Error("not unit");return mod(u,q)}
 function ok(b,s){if(!b)throw Error(s)}
 function trim(a){a=a.map(x=>mod(x));while(a.length&&a.at(-1)===0)a.pop();return a}
 function mul(a,b){if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return trim(c)}
 function sub(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)-(b[i]||0)))}
 function div(a,b){a=trim(a);let q=Array(Math.max(0,a.length-b.length+1)).fill(0);while(a.length>=b.length){let k=a.length-b.length,c=mod(a.at(-1)*inv(b.at(-1)));q[k]=c;for(let i=0;i<b.length;i++)a[i+k]=mod(a[i+k]-c*b[i]);a=trim(a)}return [trim(q),a]}
 function ppow(k,f){let u=[1],v=div([0,1],f)[1];while(k){if(k%2n)u=div(mul(u,v),f)[1];v=div(mul(v,v),f)[1];k/=2n}return u}
 function gcd(a,b){while(b.length){[a,b]=[b,div(a,b)[1]]}return a.length?a.map(x=>mod(x*inv(a.at(-1)))):[]}
 function eq(a,b){return JSON.stringify(trim(a))===JSON.stringify(trim(b))}
 function prime(q){if(q<2n)return false;for(let j=2n;j*j<=q;j+=(j===2n?1n:2n))if(q%j===0n)return false;return true}
 const data=[
 [7,13,[[[10,1],11n,[11n]],[[-4,-8,1],176n,[2n,11n]],[[5,-8,3,1],6083n,[7n,11n,79n]]]],
 [13,2,[[[-2,1],11n,[11n]],[[5,5,8,11,-5,6,7,7,-10,7,5,1],476404878956963n,[11n,3937230404603n]]]],
 [17,8,[[[-8,1],11n,[11n]],[[-10,-7,1],88n,[2n,11n]],[[-9,-4,3,1],6083n,[7n,11n,79n]],[[3,6,4,6,-11,1],6436342n,[2n,11n,292561n]],[[-3,2,8,-2,-9,1],3218171n,[11n,292561n]]]],
 [19,4,[[[-4,1],11n,[11n]],[[-10,-10,-6,8,10,-6,1],18504486n,[2n,3n,7n,11n,13n,79n]],[[-7,-4,-8,-1,10,6,6,-2,-7,-2,-3,1],952809757913926n,[2n,11n,3937230404603n]]]]];
 let factors=0,checks=0;
 const H=m=>[0,...Array.from({length:m},(_,i)=>inv(i+1))];
 const out=[];
 for(let [m,a,fs] of data){let f=[0,1];for(let [g,o,qs] of fs){g=trim(g);f=mul(f,g);let d=g.length-1;
  ok(eq(ppow(23n**BigInt(d),g),div([0,1],g)[1]),"Frobenius");
  for(let l=1;l<d;l++)if(d%l===0)ok(gcd(g,sub(ppow(23n**BigInt(l),g),[0,1])).length===1,"irreducibility");
  ok(eq(ppow(o,g),[1]),"order divides");let rem=o;
  for(let q of qs){ok(prime(q),"prime factor");ok(!eq(ppow(o/q,g),[1]),"exact order");while(rem%q===0n)rem/=q}
  ok(rem===1n,"order factorization");factors++;
 }ok(eq(f, H(m).map(v=>mod(v*m))),"factorization");
 function digit(r,s,k){const q=p**k,t=pow(a,p**(k-1),q),L=k===2?m*p+r:m*p*p+r*p+s;let z=0;
  for(let i=0;i<k;i++){const qi=p**(k-i),bound=Math.floor(L/p**(k-1-i));for(let j=1;j<=bound;j++)if(j%p)z=mod(z+p**i*inv(j,qi)*pow(t,j,qi),q)}
  return z;
 }
 let v=Array.from({length:p},(_,r)=>{let z=digit(r,0,2);ok(z%p===0,"singular");return z/p});
 let zeros=v.flatMap((z,r)=>z===0?[r]:[]);
 ok(eq(zeros,({7:[15],13:[0,13],17:[],19:[]})[m]),"second digit zeros");
 const thirds={};
 for(let r of zeros){let w=Array.from({length:p},(_,s)=>{let z=digit(r,s,3);ok(z%(p*p)===0&&z!==0,"third digit exact");return z/(p*p)});thirds[r]=w}
 // Independent direct evaluation at a Teichmuller lift, including the constant.
 function direct(n,e,k){const q=p**k,t=pow(a,p**(k-1),q);let z=p**e%q;
  for(let j=1;j<=n;j++){let u=j,v=0;while(u%p===0){u/=p;v++}if(e-v<k){let qi=p**(k-e+v);z=mod(z+p**(e-v)*inv(u,qi)*pow(t,j,qi),q)}}return z;
 }
 for(let r=0;r<p;r++){let lo=(m*p+r)*p;let n=lo;while(n%2===0||n%11!==0||n%p===0)n++;if(n<lo+p){ok(direct(n,2,2)===digit(r,0,2),"direct precision 2");checks++}}
 for(let r of zeros)for(let s=0;s<p;s+=5){let lo=(m*p*p+r*p+s)*p;let n=lo;while(n%2===0||n%11!==0||n%p===0)n++;if(n<lo+p){ok(direct(n,3,3)===digit(r,s,3),"direct precision 3");checks++}}
 // Independent determinant of multiplication by H modulo G_121/(X-a).
 const G=Array(121).fill(1),[J,rem]=div(G,[-a,1]);ok(!rem.length,"linear root");
 let N=J.length-1,mat=Array.from({length:N},()=>Array(N).fill(0));let col=div(H(m),J)[1];
 for(let j=0;j<N;j++){for(let i=0;i<col.length;i++)mat[i][j]=col[i];col=div([0,...col],J)[1]}
 let C=1;
 for(let j=0;j<N;j++){let i=j;while(i<N&&!mat[i][j])i++;ok(i<N,"unique singular root");if(i!==j){[mat[i],mat[j]]=[mat[j],mat[i]];C=mod(-C)}let u=mat[j][j];C=mod(C*u);for(let l=j+1;l<N;l++){let k=mod(mat[l][j]*inv(u));for(let h=j;h<N;h++)mat[l][h]=mod(mat[l][h]-k*mat[j][h])}}
 ok(C===({7:3,13:15,17:5,19:5})[m],"unit resultant");
 out.push({m,a,v,thirds,C,unitWitnesses:Object.fromEntries(Object.entries(thirds).map(([r,w])=>[r,w.flatMap((z,s)=>pow(C*z,11,p)===22?[s]:[])]))})
 }
 return {factors,checks,out}
}
console.log(JSON.stringify(replay(), null, 2));
