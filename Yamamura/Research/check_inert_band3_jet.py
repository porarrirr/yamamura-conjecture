"""Stable inert Band-3 vector jets and exact tame controls."""
from collections import Counter
from math import isqrt
from sympy import factorint, isprime, primerange
from flint import nmod_poly

ZERO=(0,0)
ONE=(1,0)
X=(0,1)


class Ring:
    def __init__(self,m):
        self.m=m
        self.b=(-3*pow(2,-1,m))%m

    def add(self,x,y):
        return tuple((a+b)%self.m for a,b in zip(x,y))

    def mul(self,x,y):
        a,b=x
        c,d=y
        return (a*c-3*b*d)%self.m,(a*d+b*c+self.b*b*d)%self.m

    def sc(self,x,c):
        return tuple(a*c%self.m for a in x)

    def power(self,x,k):
        r=ONE
        while k:
            if k&1:
                r=self.mul(r,x)
            x=self.mul(x,x)
            k//=2
        return r

    def conj(self,x):
        a,b=x
        return (a+self.b*b)%self.m,(-b)%self.m

    def norm(self,x):
        c,d=self.mul(x,self.conj(x))
        assert d==0
        return c

    def series(self,x,N,p):
        total=ZERO
        u=ONE
        for j in range(1,N+1):
            u=self.mul(u,x)
            if j%p:
                total=self.add(total,self.sc(u,pow(j,-1,self.m)))
        return total


def inert_order(p):
    if p in (2,3,13) or pow(-39%p,(p-1)//2,p)!=p-1:
        return None
    R=Ring(p)
    d=p*p-1
    for ell in factorint(d):
        ell=int(ell)
        while d%ell==0 and R.power(X,d//ell)==ONE:
            d//=ell
    return d


def scale(d):
    s=1
    for p,j in factorint(d).items():
        s*=int(p)**((j+1)//2)
    return s


def stable(p,D,k):
    """Evaluate the stable prefix after removing the common Frobenius phase."""
    R=Ring(p**k)
    a=R.power(X,p**(2*(k//2)))
    b=R.conj(a)
    v=ZERO
    for t in range(k):
        T=Ring(p**(k-t))
        y=a if t%2==0 else b
        M=D//p**(k-1-t)
        v=R.add(v,R.sc(T.series(y,M,p),p**t))
    return v


def at_second(p):
    R=Ring(p**2)
    a=R.power(X,p*p)
    b=R.conj(a)
    L=R.series(a,3,p)
    t=ZERO
    y=ONE
    records=[]
    for j in range(1,4*p):
        y=R.mul(y,b)
        if j%p:
            t=R.add(t,R.sc(y,pow(j,-1,p*p)))
        if j>=3*p:
            v=R.add(L,R.sc(t,p))
            assert all(x%p==0 for x in v)
            records.append(tuple(x//p for x in v))
    assert len(records)==p
    return records


def sign(p,w):
    if w==ZERO:
        return 0
    u=858*Ring(p).norm(w)%p
    q=pow(u,(p-1)//2,p)
    return 1 if q==1 else -1


def q3(n):
    return 6*(1<<(n.bit_length()-1))<=4*n<7*(1<<(n.bit_length()-1))


def find_anchor(p,d,table,sgn):
    m=scale(d)
    for e in range(2,8):
        P=p**e
        left=((isqrt(3*P-1)+m)//m)|1
        for j in range(left,isqrt(4*P-1)//m+1,2):
            s=m*j
            n=s*s
            if s%p and q3(n):
                r=n//(P//p)-3*p
                if sign(p,table[r])==sgn:
                    return s,e,r,table[r]
    raise AssertionError("no anchor")



def hensel_actual(n,p,d,k,dense=False):
    """Degree-d root lift, then actual denominators and powers."""
    m=p**k
    R=Ring(m)
    z=X
    p0=p
    for _ in range(1,k):
        T=Ring(p0*p)
        error=T.add(T.power(z,d),T.sc(ONE,-1))
        z=T.mul(z,T.add(ONE,T.sc(error,-pow(d,-1,T.m))))
        p0*=p
    assert R.power(z,n)==ONE
    P=p
    e=1
    while P*p<=n:
        e+=1
        P*=p
    assert 3*P<=n<4*P
    jump=1 if dense else p**max(e-k+1,0)
    step=R.power(z,jump)
    total=R.sc(ONE,P)
    term=ONE
    for j in range(jump,n+1,jump):
        term=R.mul(term,step)
        unit=j
        coeff=P
        while unit%p==0:
            unit//=p
            coeff//=p
        total=R.add(total,R.sc(term,coeff*pow(unit,-1,m)))
    # Match the fixed phase used by stable(), not merely its norm.
    return R.conj(total) if e%2 else total


def replay():
    p=179
    d=inert_order(p)
    assert d==801 and scale(d)==267
    assert all((inert_order(q) or 0)%2==0 for q in primerange(5,p))
    F=Ring(p)
    v=ZERO
    y=ONE
    values=[v]
    for j in range(1,p):
        y=F.mul(y,X)
        v=F.add(v,F.sc(y,pow(j,-1,p)))
        values.append(v)
    repeated={x:t for x,t in Counter(values).items() if t>1}
    assert repeated=={ZERO:2} and values[3]==ZERO
    rows=at_second(p)
    assert Counter(sign(p,row) for row in rows)=={1:93,-1:86}
    for r,row in enumerate(rows):
        v=stable(p,3*p+r,2)
        assert v==tuple(p*x for x in row)

    n=96921
    P=p*p
    h=nmod_poly([3,-(-3*pow(2,-1,p))%p,1],p)
    S=nmod_poly([1]*n,p)
    C,rest=divmod(S,h)
    assert not rest
    coeff=[0]*(3*P+1)
    for j in range(1,4):
        coeff[j*P]=pow(j,-1,p)
    g=nmod_poly(coeff,p)
    comp=C.resultant(g)
    want=8*n*n*pow(3861,-1,p)*pow(3,3-n,p)%p
    assert comp==want
    assert hensel_actual(n,p,d,2,True)==stable(p,n//p,2)
    # Independent Hensel lifts for both Q3 anchors and a depth-3 control.
    for s,e,r,w,sgn in ((56871,4,26,(48,112),-1),(57405,4,37,(93,10),1)):
        n=s*s
        assert q3(n) and n//p**(e-1)==3*p+r and s%p
        assert hensel_actual(n,p,d,2)==tuple(p*x for x in w)
        assert sign(p,w)==sgn
        print(s,n,r,w,F.norm(w),(858*F.norm(w))%p,sgn)
    n=4539**2
    D=n//p**2
    assert hensel_actual(n,p,d,2)==stable(p,D,2)
    # The deeper branch formula compares actual vector increments.
    n=56871**2
    U=n//p**2
    D,r=divmod(U,p)
    hi=stable(p,U,3)
    start=stable(p,D*p,3)
    assert hensel_actual(n,p,d,3)==hi
    step=F.mul(F.power(X,D*p),values[r])
    assert Ring(p**3).add(start,tuple(p*p*x for x in step))==hi
    for s,a in ((56871,25),(57405,1)):
        t=s*p**a+534
        n=t*t
        assert q3(n) and n//p**(3+2*a)==s*s//p**3
        assert t%p and n%d==0
    print("PASS: 179 vector prefixes, all smaller odd primes excluded, dense degree-96921 control, three Q3/different-depth controls and two transported Q3 anchors")


if __name__=="__main__":
    replay()
