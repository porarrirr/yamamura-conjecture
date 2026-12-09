"""Exact checks of the fourth-band shifted-square transfer (Python + SymPy)."""
import sys, time, resource
import sympy as sp

BASES = (3,5,7,11,13,17,23)
CERT_PRIMES = (73,11,211,67,131,137,47933)

def mul(a, b, p):
    r = [0]*5
    for i in range(3):
        for j in range(3):
            r[i+j] = (r[i+j]+a[i]*b[j])%p
    # Q = X^3 + (4/3)X^2 + 2X + 4
    for k in (4,3):
        for j, v in enumerate((4,2,4*pow(3,-1,p)%p)):
            r[k-3+j] = (r[k-3+j]-r[k]*v)%p
    return tuple(r[:3])

def add(a,b,p):
    return tuple((u+v)%p for u,v in zip(a,b))

def geom(n,p):
    # Pair (X^n, G_n) in F_p[X]/(Q); no period assumption.
    if n == 0: return (1,0,0),(0,0,0)
    u,v=geom(n//2,p)
    s=add(v,mul(u,v,p),p); w=mul(u,u,p)
    if n%2: return mul(w,(0,1,0),p),add(s,w,p)
    return w,s

def norm(a,p):
    u,v,w=[mul(a,b,p) for b in ((1,0,0),(0,1,0),(0,0,1))]
    return (u[0]*(v[1]*w[2]-v[2]*w[1])-v[0]*(u[1]*w[2]-u[2]*w[1])+w[0]*(u[1]*v[2]-u[2]*v[1]))%p

def compressed(n,p):
    return norm(geom(n,p)[1],p)*pow(pow(4,-1,p),n-1,p)%p

def trim(a):
    while a and not a[-1]: a.pop()
    return a

def rem(a,b,p):
    a=a.copy(); inv=pow(b[-1],-1,p); nz=[(i,c) for i,c in enumerate(b) if c]
    while len(a)>=len(b):
        k=len(a)-len(b); t=a[-1]*inv%p
        for j,c in nz: a[k+j]=(a[k+j]-t*c)%p
        trim(a)
    return a

def resultant(a,b,p):
    a,b=trim(a.copy()),trim(b.copy()); r=1
    while len(b)>1:
        m,n=len(a)-1,len(b)-1; c=rem(a,b,p)
        if not c: return 0
        r=r*pow(b[-1],m-len(c)+1,p)%p
        if m*n%2:r=-r
        a,b=b,c
    return r*pow(b[0],len(a)-1,p)%p if b else 0

def direct(n,p):
    # Full normalized polynomial from its coefficient valuations.
    A=[0]*(n+1)
    for k in range(1,n+1):
        j=k; v=0
        while j%p==0: j//=p; v+=1
        if v==2: A[k]=pow(j,-1,p)
    return resultant([1]*n,A,p)

def main():
    t=time.monotonic(); x=sp.Symbol('x'); B=12*x+6*x**2+4*x**3+3*x**4
    C={d-2:int(sp.resultant(sum(x**i for i in range(d*d)),B,x)) for d in BASES}
    assert C[1]==203832571 and C[3]==38157987019164452131637275
    def parity(r,p):
        v=0
        while r%p==0: r//=p; v^=1
        return v
    for i,p in enumerate(CERT_PRIMES):
        assert [parity(C[d-2],p) for d in BASES]==[int(i==j) for j in range(len(BASES))]
    tests=directs=qualifying=eligible=0
    for p in map(int,sp.primerange(7,10001)):
        if all(c%p for c in C.values()):
            eligible+=1; qualifying+=any(pow(c%p,(p-1)//2,p)==p-1 for c in C.values())
        for b,c in C.items():
            d=(2+b)**2
            for e in (6,12):
                q=p**e; n=(2*q+b)**2
                assert 4*q*q<=n<5*q*q
                actual=compressed(n,p)
                expected=c*pow(3,n-d,p)*pow(pow(12,-1,p),n-1,p)%p
                assert actual==expected,(p,b,e,actual,expected)
                tests+=1
            if p<=31:
                n=(2*p+b)**2
                if 4*p*p<=n<5*p*p:
                    assert direct(n,p)==compressed(n,p),(p,b,n)
                    directs+=1
    print('integer resultant certificates:',len(C),'; modular transfer checks:',tests,'full-degree modular resultant comparisons:',directs)
    print('eligible primes:',eligible,'primes witnessing at least one family:',qualifying)
    print('Python',sys.version.split()[0],'SymPy',sp.__version__,'elapsed',round(time.monotonic()-t,3),'s; peak RSS',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,'KiB')

if __name__=='__main__': main()
