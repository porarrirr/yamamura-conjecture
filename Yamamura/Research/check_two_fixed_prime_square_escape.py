"""Exact controls for fixed two-prime square escapes; Python 3.13/SymPy 1.14."""
import math
from sympy import Poly, symbols


def primes(y):
    return [p for p in range(2,y+1) if all(p%d for d in range(2,math.isqrt(p)+1))]


def power(n,p):
    lo,hi=0,n.bit_length()+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if p**mid<=n: lo=mid
        else: hi=mid
    return p**lo


def exact(n,y):
    Q=power(n,2)
    return 6*Q<=4*n<7*Q and all(n<2*power(n,p) for p in primes(y) if p!=2)


def char_at(n,p,reduce=True):
    m=n//power(n,p)
    if m==1:return 1
    # h = m H_m/X, monic
    d=m-1; h=[m*pow(j,-1,p)%p for j in range(1,m)]
    one=[1]+[0]*(d-1); zero=[0]*d
    def times_x(a):
        c=a[-1]; return [((a[i-1] if i else 0)-c*h[i])%p for i in range(d)]
    def mul(a,b):
        c=[0]*(2*d-1)
        for i,v in enumerate(a):
            if v:
                for j,w in enumerate(b):c[i+j]+=v*w
        for i in range(2*d-2,d-1,-1):
            v=c[i]%p
            if v:
                for j,w in enumerate(h):c[i-d+j]-=v*w
        return [v%p for v in c[:d]]
    # h divides G_M, even with multiplicities, so reduce n modulo M
    M=p*math.lcm(*(p**i-1 for i in range(1,d+1)))
    k=n%M if reduce else n; x=one; w=zero
    for bit in bin(k)[2:]:
        w=[(u+v)%p for u,v in zip(w,mul(x,w))]; x=mul(x,x)
        if bit=='1':w=[(u+v)%p for u,v in zip(w,x)]; x=times_x(x)
    cols=[]
    for _ in range(d):cols.append(w);w=times_x(w)
    A=[list(row) for row in zip(*cols)]; det=1
    for i in range(d):
        j=next((j for j in range(i,d) if A[j][i]),None)
        if j is None:return 0
        if j!=i:A[i],A[j]=A[j],A[i];det=-det
        v=A[i][i];det=det*v%p; inv=pow(v,-1,p)
        for j in range(i+1,d):
            c=A[j][i]*inv%p
            for k in range(i+1,d):A[j][k]=(A[j][k]-c*A[i][k])%p
    return 1 if pow(det,(p-1)//2,p)==1 else -1


def direct_char(n,p):
    x=symbols('x'); m=n//power(n,p)
    G=Poly.from_list([1]*n,x,modulus=p)
    H=Poly.from_list([pow(j,-1,p) for j in range(m,0,-1)]+[0],x,modulus=p)
    res=int(G.resultant(H))%p
    return 0 if res==0 else (1 if pow(res,(p-1)//2,p)==1 else -1)


def main():
    checks=0
    for s in range(3,26,2):
        n=s*s
        for p in primes(min(n,31))[1:]:
            assert char_at(n,p)==direct_char(n,p),(n,p)
            checks+=1
    print('independent full modular resultant checks:',checks)
    rows=[(3,5,1,1119,23),(3,7,1,710,53),(5,7,2,500,53),(11,13,6,1415,43)]
    for q,r,a,b,p in rows:
        n=q**(2*a)*r**(2*b)
        assert exact(n,19)
        assert char_at(n,p)==char_at(n,p,False)==-1
        print(q,r,a,b,n.bit_length(),p,n//power(n,p))
    print('PASS: 4 exact all-prime<=19 escapes, 4 exact nonresidue witnesses with unreduced-exponent controls')


if __name__=='__main__':main()
