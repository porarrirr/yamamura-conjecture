from math import isqrt, lcm
from sympy import Poly, Symbol, cyclotomic_poly, divisors
x=Symbol('x')

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def det_mod(M,p):
    M=[row[:] for row in M]; z=1
    for i in range(len(M)):
        j=next((j for j in range(i,len(M)) if M[j][i]%p),None)
        if j is None:return 0
        if i!=j:M[i],M[j]=M[j],M[i];z=-z
        a=M[i][i]%p;z=z*a%p; inv=pow(a,-1,p)
        for j in range(i+1,len(M)):
            t=M[j][i]*inv%p
            if t:
                for k in range(i+1,len(M)):M[j][k]=(M[j][k]-t*M[i][k])%p
            M[j][i]=0
    return z%p

def harmonic_resultant(m,p):
    # Multiplication by H_m on F_p[X]/(1+...+X^(m-1)).
    a=[0]+[pow(k,-1,p) for k in range(1,m+1)]
    a[0]=a.pop() # X^m=1
    M=[[0]*(m-1) for _ in range(m-1)]
    for j in range(m-1):
        for i in range(m-1):M[i][j]=(a[(i-j)%m]-a[(m-1-j)%m])%p
    return sum(a)%p,det_mod(M,p)

def unit(a,p):
    assert a>0
    while a%p==0:a//=p
    return a%p

def chi(a,p):return pow(unit(a,p),(p-1)//2,p)

def hard(n):
    T=1<<(n.bit_length()-3)
    return 6*T<=n<7*T

if __name__=='__main__':
    pairs=[(9,7129),(25,312408463),(49,23982193),(81,88493),(81,2845201),(225,439),(361,397),(529,397373)]
    for m,p in pairs:
        assert prime(p) and p>m and isqrt(m)**2==m and m%2==1
        h,r=harmonic_resultant(m,p)
        H=Poly.from_list([pow(k,-1,p) for k in range(m,0,-1)]+[0],x,modulus=p)
        g=Poly.from_list([1]*m,x,modulus=p)
        assert int(g.resultant(H))%p==r and h==0 and pow(r,(p-1)//2,p)==p-1
        k=next(k for k in range(1,100) if hard(m*p**(2*k)))
        print(m,p,r,k,m*p**(2*k),flush=True)
    count=0; singular=0
    for n in range(3,46,2):
        L=lcm(*range(1,n+1)); A=Poly(L+sum((L//k)*x**k for k in range(1,n+1)),x)
        R={d:int(Poly(cyclotomic_poly(d,x),x).resultant(A)) for d in divisors(n) if d>1}
        for p in range(3,n+1,2):
            if not prime(p) or n%p:continue
            for d,v in R.items():
                if d%p==0:
                    assert chi(v,p)==1
                    singular+=v%p==0;count+=1
    print('exact norm controls',count,'singular',singular)
