/* Optional radix-{2,3,5,7,11} split-field backend for the CRT cross norm.
 * Input p prime, D=d*3^k | p-1, p < 2^61; all radices <=11.
 * Accumulate each radix output in 128 bits before one reduction.
 */
#include <stdint.h>
#include <stdlib.h>
#include <stddef.h>

typedef uint64_t u64;
typedef __uint128_t u128;

static u64 mul(u64 a, u64 b, u64 p) { return (u128)a*b%p; }
static u64 pw(u64 a, u64 m, u64 p) {
    u64 z=1;
    while(m){ if(m&1)z=mul(z,a,p); a=mul(a,a,p); m>>=1; }
    return z;
}
static int gcd(int a,int b) {
    while(b){int z=a%b;a=b;b=z;} return a;
}
static int radix(int n) {
    const int R[]={11,7,5,3,2};
    for(int i=0;i<5;i++)if(n%R[i]==0)return R[i];
    return 0;
}
typedef struct {int n,r,m;u64 *W;const int *ix;int count;} Layer;
static void transform(u64 *out,u64 *work,const u64 *in,int stride,
                      const Layer *t,u64 p) {
    if(t->n==1){out[0]=in[0];return;}
    int r=t->r,m=t->m;
    for(int j=0;j<r;j++)transform(work+j*m,out+j*m,in+j*stride,stride*r,t+1,p);
    for(int i=0;i<t->count;i++){
        int k=t->ix[i],b=k%m;
        const u64 *v=t->W+(size_t)i*r;
        u128 s=work[b];
        for(int j=1;j<r;j++)s+=(u128)work[j*m+b]*v[j];
        out[k]=s%p;
    }
}
static int dft(u64*out,u64*work,const u64 *in,int n,u64 z,u64 p,int primitive) {
    Layer t[32]={0};
    int *idx[32]={0},depth=0,need=primitive,ok=0;
    for(int m=n,step=1;;depth++){
        Layer *L=t+depth;L->n=m;
        if(m==1)break;
        int r=radix(m);
        if(!r)goto clean;
        L->r=r; L->m=m/r;
        idx[depth]=malloc((size_t)m*sizeof(int));
        L->W=malloc((size_t)r*m*sizeof(u64));
        if(!idx[depth]||!L->W)goto clean;
        L->ix=idx[depth];
        u64 w=pw(z,step,p),x=1;
        for(int a=0;a<m;a++,x=mul(x,w,p))if(!need||gcd(a,m)==1){
            int i=L->count++;
            idx[depth][i]=a;
            u64 y=1;
            for(int j=1;j<r;j++){y=mul(y,x,p);L->W[(size_t)i*r+j]=y;}
        }
        step*=r;m/=r;
    }
    transform(out,work,in,1,t,p);
    ok=1;
clean:
    for(int i=0;i<=depth;i++){free(idx[i]);free(t[i].W);}
    return ok;
}
/* Return coefficients of the degree < e inverse transform, with zero samples
 * at the unused nonprimitive base roots. Python projects modulo Phi_e. */
int split_coeffs(int n,int d,int q,int k,u64 p,u64 den,u64 *out) {
    if(n<=0||n>10000000||q<2||q>11||radix(q)!=q||d<=0||d>1000000
       ||d%(q*q)||k<0||k>2||p>=((u64)1<<61))return 0;
    int m=k==0?1:k==1?3:9,e=d/q,D=d*m;
    if((p-1)%D || p<=(u64)n || gcd(d,m)!=1) return 0;
    u64 z=0;
    for(u64 a=2;a<p;a++){
        u64 w=pw(a,(p-1)/D,p);
        if(!w||pw(w,D,p)!=1)continue;
        int h=D,ok=1;
        while(h>1){
            int r=radix(h);
            if(!r||pw(w,D/r,p)==1){ok=0;break;}
            while(h%r==0)h/=r;
        }
        if(ok){z=w;break;}
    }
    if(!z)return 0;
    u64 *in=calloc((size_t)D,sizeof(u64)),*vals=malloc((size_t)D*sizeof(u64)),
        *work=malloc((size_t)D*sizeof(u64)),*inv=malloc((size_t)(n+1)*sizeof(u64)),
        *base=calloc((size_t)e,sizeof(u64));
    int *counts=calloc((size_t)e,sizeof(int));
    int ok=0;
    if(!in||!vals||!work||!inv||!base||!counts)goto clean;
    in[0]=1;inv[1]=1;
    for(int j=1;j<=n;j++){
        if(j>1)inv[j]=p-mul(p/j,inv[p%j],p);
        int h=j%D;u64 v=in[h]+inv[j];
        in[h]=v>=p?v-p:v;
    }
    if(!dft(vals,work,in,D,z,p,1))goto clean;
    for(int h=0;h<e;h++)if(gcd(h,e)==1)base[h]=1;
    int exp=m+d;
    for(int i=0;i<D;i++)if(gcd(i,D)==1){
        int h=i%e;
        base[h]=mul(base[h],vals[(int64_t)i*exp%D],p);
        counts[h]++;
    }
    int len=q*(k==0?1:k==1?2:6);
    for(int h=0;h<e;h++)if(counts[h]!=(gcd(h,e)==1?len:0))goto clean;
    if(!dft(out,work,base,e,pw(z,D-D/e,p),p,0))goto clean;
    u64 tag=mul(pw(e,p-2,p),pw(den,len,p),p);
    for(int h=0;h<e;h++)out[h]=mul(out[h],tag,p);
    ok=1;
clean:
    free(in);free(vals);free(work);free(inv);free(base);free(counts);return ok;
}
