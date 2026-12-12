/* Two-digit exact reciprocal evaluation; no FLINT dependency.
 * Inputs: n, verified prime p > n, stationary residue x.
 * Per-digit arithmetic uses unsigned 128-bit products. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <assert.h>
typedef uint64_t U;
typedef __uint128_t W;
typedef struct{U a,b;} pair;
static U p;
static pair mul(pair x,pair y){
 W z=(W)x.a*y.a;
 return (pair){z%p,(z/p+(W)x.a*y.b+(W)x.b*y.a)%p};
}
static pair add(pair x,pair y){
 U a=x.a+y.a;
 return (pair){a%p,(x.b+y.b+a/p)%p};
}
static pair powp(pair x,U n){
 pair y={1,0};
 for(;n;n>>=1,x=mul(x,x))if(n&1)y=mul(y,x);
 return y;
}
static pair recip(U j,U inv){
 W z=(W)j*inv-1;
 assert(z%p==0);
 U a=(z/p*inv)%p;
 return (pair){inv,a?p-a:0};
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 U n=strtoull(argv[1],0,10);p=strtoull(argv[2],0,10);U root=strtoull(argv[3],0,10);
 assert(p<UINT64_MAX/4&&p>n&&root<p);
 pair r=powp((pair){root,0},p),v0=powp(r,n);
 printf("lift (%"PRIu64",%"PRIu64") check (%"PRIu64",%"PRIu64")\n",r.a,r.b,v0.a,v0.b);fflush(stdout);
 assert(v0.a==1&&v0.b==0);
 U *v=malloc((n+1)*sizeof(U));assert(v);v[1]=1;
 pair direct={1,0}, horner={0,0}, t=r;
 for(U j=1;j<=n;j++){
  if(j>1)v[j]=p-(W)(p/j)*v[p%j]%p;
  direct=add(direct,mul(t,recip(j,v[j])));
  t=mul(t,r);
 }
 printf("direct (%"PRIu64",%"PRIu64")\n",direct.a,direct.b);fflush(stdout);
 for(U j=n;j;j--)horner=add(mul(horner,r),recip(j,v[j]));
 horner=add(mul(horner,r),(pair){1,0});
 printf("horner (%"PRIu64",%"PRIu64")\n",horner.a,horner.b);fflush(stdout);
 assert(direct.a==horner.a&&direct.b==horner.b);
 free(v);
}
