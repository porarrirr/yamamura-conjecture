"""Independent controls for dual_band_square.cpp. Python 3 + SymPy."""
import subprocess, sys, random
from sympy import Poly, symbols, resultant, isprime, prevprime, legendre_symbol

X=symbols('X')
def cpp(exe,n,p,m):
    return int(subprocess.check_output([exe,'sign',str(n),str(p)],text=True).split()[m-2])

def direct(n,p,m):
    # pF_n mod p = H_m(X)^p, computed independently from normalized coefficients.
    g=Poly.from_dict({(i,):1 for i in range(n)},X,modulus=p)
    f=Poly.from_dict({(i,):pow(i//p,-1,p) for i in range(p,n+1,p)},X,modulus=p)
    assert n//p==m
    return int(legendre_symbol(int(g.resultant(f))%p,p))

def lucas(j,p):
    # trace of matrix [[-3,-12],[1,0]]^j: (2alpha)^j+(2beta)^j.
    def mul(a,b):
        return tuple(sum(a[2*i+k]*b[2*k+l] for k in range(2))%p for i in range(2) for l in range(2))
    r=(1,0,0,1); a=(-3%p,-12%p,1,0)
    while j:
        if j&1:r=mul(r,a)
        a=mul(a,a);j//=2
    return (r[0]+r[3])%p

def independent(n,p,m):
    k=n-m*p
    if m==2:return int(legendre_symbol(3*(pow(2,k+2,p)+1)%p,p))
    assert k>=6 and k%2==0
    if legendre_symbol(-39,p)==1:
        j=k+3;v=11*(pow(2,j,p)+pow(6,j,p)-lucas(j,p))
    else:
        j=k-3;v=11*(pow(2,j,p)*(pow(3,k+3,p)+1)-27*lucas(j,p))
    return int(legendre_symbol(v%p,p))

def main(exe):
    count=0; zero=0
    for s in range(9,16,2):
        n=s*s
        for m in (2,3):
            for p in range(max(14,n//(m+1)+1), (n-1)//m+1):
                if not isprime(p):continue
                a=cpp(exe,n,p,m);b=direct(n,p,m)
                assert a==b,(s,p,m,a,b)
                count+=1;zero+=a==0
    rng=random.Random(20261209);large=0
    for s in [42000003,44000001,42069583,42089941,42176123]+[rng.randrange(21000001,22000000)*2+1 for _ in range(100)]:
        n=s*s
        for m in (2,3):
            p=prevprime((n-1)//m+1)
            for _ in range(4):
                assert isprime(p) and n//(m+1)<p and m*p<n
                a=cpp(exe,n,p,m);b=independent(n,p,m)
                assert a==b,(s,p,m,a,b)
                p=prevprime(p);large+=1
    print(f'{count} full finite-field resultants ({zero} singular); {large} large independent short-offset controls: PASS')
if __name__=='__main__':main(sys.argv[1])
