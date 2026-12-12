/* Exact factorized stationary transform. Input q,p must be primes, p > q^2.
 * Prefer official FLINT headers via -DSYSTEM_FLINT; fallback matches pinned
 * 64-bit FLINT 3.6.0 from the python-flint 0.9.0 wheel. */
#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <inttypes.h>
#include <assert.h>
#include <time.h>
#ifdef SYSTEM_FLINT
#include <flint/nmod_poly.h>
#else
typedef unsigned long ulong;
typedef struct {ulong n,ninv,norm;} nmod_t;
typedef struct {ulong *coeffs; long alloc,length; nmod_t mod;} nmod_poly_struct;
typedef nmod_poly_struct nmod_poly_t[1];
extern void nmod_poly_init(nmod_poly_t,ulong);
extern void nmod_poly_clear(nmod_poly_t);
extern void nmod_poly_set_coeff_ui(nmod_poly_t,long,ulong);
extern void nmod_poly_mul(nmod_poly_t,const nmod_poly_t,const nmod_poly_t);
#endif
typedef uint64_t U;
typedef __uint128_t W;
static U p;
static U mul(U a,U b){return (W)a*b%p;}
static U power(U a,U e){U r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
static U coeff(nmod_poly_t a,U i){return i<(U)a->length?a->coeffs[i]:0;}
static void apply(nmod_poly_t out,nmod_poly_t a,nmod_poly_t b,const U *w,U q){
 for(U j=0;j<q;j++) nmod_poly_set_coeff_ui(a,j,mul(coeff(a,j),w[j]));
 nmod_poly_mul(out,a,b);
}
static U val(nmod_poly_t out,const U *w,U j,U q){return mul((coeff(out,j)+coeff(out,j+q))%p,w[j]);}
int main(int argc,char **argv){
 if(argc!=4 && argc!=5)return 2;
 U q=strtoull(argv[1],0,10), n=q*q;
 p=strtoull(argv[2],0,10); U r=strtoull(argv[3],0,10), prime=p;
 int lift=argc==5;
 if(lift && (argv[4][0]!='2' || argv[4][1] || (W)p*p>=UINT64_MAX/2))return 2;
 assert(p<UINT64_MAX/2&&p>n&&q%2&&power(r,n)==1&&power(r,n/q)!=1);
 assert(q>=3&&n/q==q&&n<=SIZE_MAX/sizeof(U));
 U *table=malloc(n*sizeof(U)),*w=malloc(q*sizeof(U)),*wi=malloc(q*sizeof(U));
 assert(table&&w&&wi);
 table[0]=0;table[1]=1;
 for(U j=2;j<n;j++)table[j]=p-mul(p/j,table[p%j]);
 table[0]=power(n,p-2);
 if(lift){
  p=prime*prime;
  r=power(r,prime);
  assert(power(r,n)==1);
  for(U j=0;j<n;j++){
   U v=table[j], t=mul(j?j:n,v);
   table[j]=mul(v,(p+2-t)%p);
  }
 }
 table[0]=(table[0]+1)%p;
 U omega=power(r,q);
 for(U i=0;i<q;i++){w[i]=power(omega,((W)i*i*((q+1)/2))%q);wi[i]=power(w[i],q-1);}
 nmod_poly_t b; nmod_poly_init(b,p);
 for(U i=0;i<q;i++)nmod_poly_set_coeff_ui(b,i,wi[i]);
 U roots=0,check=0;
#ifdef _OPENMP
 #pragma omp parallel
#endif
 {
 nmod_poly_t a,out;nmod_poly_init(a,p);nmod_poly_init(out,p);
#ifdef _OPENMP
 #pragma omp for schedule(static)
#endif
 for(U c=0;c<q;c++){
  for(U d=0;d<q;d++)nmod_poly_set_coeff_ui(a,d,table[c+q*d]);
  apply(out,a,b,w,q); for(U j=0;j<q;j++)table[c+q*j]=val(out,w,j,q);
 }
 U check_local=0, roots_local=0;
#ifdef _OPENMP
 #pragma omp for schedule(static)
#endif
 for(U j=0;j<q;j++){
  U twist=power(r,j);
  U t=1;for(U c=0;c<q;c++,t=mul(t,twist))nmod_poly_set_coeff_ui(a,c,mul(t,table[c+q*j]));
  apply(out,a,b,w,q);
  for(U k=0;k<q;k++){
   U i=j+q*k,u=val(out,w,k,q);
   check_local=(check_local+u)%p;
   if(u%prime==0&&i) {
#ifdef _OPENMP
    #pragma omp critical(split_output)
#endif
    {
    printf("root %" PRIu64 " index %" PRIu64 " order %" PRIu64,power(r,i)%prime,i,j?n:q);
    if(lift)printf(" digit %" PRIu64,u/prime);
    putchar('\n');fflush(stdout);
    }
    roots_local++;
   }
  }
 }
#ifdef _OPENMP
 #pragma omp critical(split_output)
#endif
 {check=(check+check_local)%p; roots+=roots_local;}
 nmod_poly_clear(a);nmod_poly_clear(out);
 }
  /* Sum over all points = n times folded constant. */
 assert(check==(n+1)%p);
 printf("roots %" PRIu64 " cpu %.2f sec\n",roots,(double)clock()/CLOCKS_PER_SEC);
 nmod_poly_clear(b);free(table);free(w);free(wi);
}
