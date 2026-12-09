from math import prod
import sys
from sympy import factorint, jacobi_symbol, legendre_symbol, isprime, primerange

def C(r): return (2**r+1)//3
def signminus2(a): return 1 if a%8 in (1,3) else -1
def seed(n,p): return 3*(pow(2,n,p)+1)%p
def predicted(n,p):
    k=3*p-n
    if k==2:return 1
    z=pow(2,k-3,p)
    return int(legendre_symbol(3*z*(z+1),p))

count=0
for s in range(5,1002,2):
    n=s*s
    for p in primerange(n//3+1,min(n//2+1,n//3+102)):
        if p<5:continue
        assert predicted(n,p)==legendre_symbol(seed(n,p),p),(s,p)
        count+=1
print('short direct controls',count)

count=0
with open(sys.argv[1]) as f:
    for line in f:
        if not line.startswith('sample '):continue
        _,s,p,k,v=line.split();s,p,k,v=map(int,(s,p,k,v));n=s*s
        assert isprime(p) and 2*p<=n<3*p and k==3*p-n
        assert pow(seed(n,p),(p-1)//2,p)==p-1
        assert pow(v,(p-1)//2,p)==p-1
        count+=1
s,p=42230777,594479508675419;n=s*s
assert isprime(p) and 3*p-n==2528 and pow(seed(n,p),(p-1)//2,p)==p-1
print('large controls',count+1)

checks=0; primechecks=0
for mode,qs in [(0,[5,11,17,23]),(1,[7,13,19])]:
    seen=set()
    for q in qs:
        if mode==0:
            M=C(q); A,B=1,q+3; eps=signminus2(3*(q+4))
        else:
            M=C(3*q)//3; A,B=3,q+1
            pmod=next(p for p in range(1,25,2) if p%8==(q+4)%8 and p%3==2)
            eps=int(jacobi_symbol(6,pmod))
        fs=factorint(M); assert not seen.intersection(fs);seen.update(fs)
        assert any(e%2 for e in fs.values());T=1;S=1
        for ell,e in fs.items():
            assert ell>=2*q+1 and (A*B)%ell
            Z=1+int(legendre_symbol(-B*pow(A,-1,ell),ell));T*=ell-Z
            S*= -int(legendre_symbol(A,ell)) if e%2 else ell-Z
            if ell<10000:
                vals=[int(legendre_symbol(A*x*x+B,ell)) for x in range(ell)]
                assert vals.count(0)==Z and sum(vals)==-legendre_symbol(A,ell)
                checks+=ell
        assert T>abs(S) and (T-eps*S)%2==0
        if prod(fs)<100000:
            vals=[eps*int(jacobi_symbol(A*x*x+B,M)) for x in range(prod(fs))]
            assert vals.count(-1)==(T-eps*S)//2
        for x in range(5,1002,2):
            if mode==0:
                if x%3==0:continue
                n=x*x;p=(n+q+3)//3
                assert 3*p==n+q+3
            else:n=(3*x)**2;p=3*x*x+q+1
            if not isprime(p) or not 2*p<=n<3*p:continue
            assert legendre_symbol(seed(n,p),p)==eps*jacobi_symbol(A*x*x+B,M),(mode,q,x,p)
            primechecks+=1
        print('pool',mode,q,'factors',fs,'T',T,'S',S,'eps',eps)
print('local enumeration',checks,'prime controls',primechecks)
