"""Exact trace-angle, cubic index, and real interlacing controls."""
from itertools import product
from flint import fmpq, fmpq_poly, nmod_poly
from sympy import Poly, Rational, Symbol


def lifts(n):
    T = fmpq_poly([0, 1])
    m = (n+1)//2
    C = [fmpq_poly([2]), T]
    for _ in range(2, m+1):
        C.append(T*C[-1]-C[-2])
    p = fmpq_poly([fmpq(2,m)]) + C[m]
    for j in range(1, m):
        p += (fmpq(1,m+j)+fmpq(1,m-j))*C[j]
    b = fmpq_poly([1])+sum(C[1:m],fmpq_poly())
    return p, b, C[m]


def md(x,powp):
    return int(x.numerator)*pow(int(x.denominator),-1,powp)%powp


def ch(x,p):
    assert x%p
    return 1 if pow(x%p,(p-1)//2,p)==1 else -1


def val(x,p):
    assert x
    v=0
    while x%p==0:
        x//=p
        v+=1
    return v


def ev(f,x,powp):
    y=0
    for c in reversed(f.coeffs()):
        y=(y*x+md(c,powp))%powp
    return y


def hensel(B,t,p,k):
    modulus=p
    for _ in range(1,k):
        w=modulus*p
        u=ev(B,t,w)
        assert u%modulus==0
        t+=modulus*((-u//modulus)*pow(ev(B.derivative(),t,p),-1,p)%p)
        modulus=w
    assert ev(B,t,modulus)==0
    return t,modulus


def quadratic_eval(F,t,Q):
    # Evaluate in Z/Q[X]/(X²-tX+1).
    r=s=0
    for c in reversed(F):
        r,s=(md(c,Q)-s)%Q,(r+t*s)%Q
    return r,s


def disc(f):
    n=f.degree()
    return (-1)**(n*(n-1)//2)*f.resultant(f.derivative())/f[n]


def anchor():
    n,p=21,41
    m=(n+1)//2
    T=fmpq_poly([0,1])
    P,B,C=lifts(n)
    t,Q=hensel(B,30,p,7)
    assert m*C-(T+2)*C.derivative()==-2*m*B
    assert ch((t*t-4)%p,p)==-1
    base_mod=nmod_poly([md(x,p) for x in P.coeffs()],p)
    repeated=base_mod.gcd(base_mod.derivative())
    assert repeated==nmod_poly([-30,1],p)**2
    I=m*P-(T+2)*P.derivative()
    imod=nmod_poly([md(x,p) for x in I.coeffs()],p)
    assert imod.gcd(imod.derivative())==nmod_poly([-30,1],p)
    counts={}
    for shift in range(p):
        R=P+p*shift*C
        a=ev(R,t,Q)*pow(2,-1,Q)%Q
        b=ev(R.derivative(),t,Q)*pow(n+1,-1,Q)%Q
        inv=(a-(t+2)*b)%Q
        assert inv==(ev(P,t,Q)*pow(2,-1,Q)-(t+2)*ev(P.derivative(),t,Q)*pow(n+1,-1,Q))%Q
        x,y=quadratic_eval([fmpq(1+p*shift)]+[fmpq(1,j) for j in range(1,n+1)],t,Q)
        norm=(x*x+t*x*y+y*y)%Q
        assert norm==(a*a-(t*t-4)*b*b)%Q
        va=val(a,p); vb=val(b,p)
        assert min(va,vb)==1 and val(inv,p)==1
        S=m*R-(T+2)*R.derivative()
        assert val(int(disc(S).numerator),p)==1
        va,vb=min(va,2),min(vb,2)
        vd=disc(R)
        v=val(int(vd.numerator),p)
        assert v==(3 if vb<va else 2)
        sig=ch(norm//p**2,p)
        if va<vb:
            assert sig==1
        if vb<va:
            assert sig==-1
        if shift==0:
            print(f"actual n={n}, p={p}: a,b depths {va},{vb}; angle {sig}; index depth {v}")
        key=(va,vb,sig,v)
        counts[key]=counts.get(key,0)+1
    assert sum(v for (_,_,s,_),v in counts.items() if s==1)==20
    assert sum(v for (_,_,s,_),v in counts.items() if s==-1)==21
    assert counts[1,2,1,2]==1 and counts[2,1,-1,3]==1
    return counts


def generic_cubics():
    checked=ties=0
    for p,d,e,c0 in product((5,7,17,41,73),range(1,5),range(1,7),(1,2,3)):
        if c0%p==0: continue
        # One extra digit keeps the cubic discriminant nonzero on tie controls.
        Q=fmpq_poly([p**e*(c0+p),p**d,2*p**min(d,e),1])
        z=int(disc(Q))
        assert z
        r,s=3*d,2*e
        w=val(z,p)
        assert w>=min(r,s)
        if r!=s:
            assert w==min(r,s)
            assert (z//p**w)%p==(-4 if r<s else -27*c0*c0)%p
        else:
            if w>r: ties+=1
        checked+=1
    assert ties
    return checked,ties


def anti_zero_gate():
    checked=0
    for p in (5,13,17,29,41,53,73):
        for t in range(p):
            if t*t%p==4 or ch(t*t-4,p)!=-1:continue
            if ch(t+2,p)!=1:continue
            for b in range(1,p):
                a=(t+2)*b%p
                assert ch(a*a-(t*t-4)*b*b,p)==1
                checked+=1
    return checked


def real_interlacing():
    X=Symbol("X")
    def intervals(P):
        f=Poly.from_list([Rational(int(a.numerator),int(a.denominator))
                          for a in reversed(P.coeffs())],X)
        roots=f.intervals(eps=Rational(1,10**12))
        assert len(roots)==P.degree() and all(k==1 for _,k in roots)
        return [x for x,_ in roots]
    for n in range(3,56,2):
        P,B,_=lifts(n)
        m=(n+1)//2
        I=m*P-(fmpq_poly([2,1]))*P.derivative()
        a,b,c=intervals(I),intervals(B),intervals(P)
        assert P.derivative().gcd(B).degree()==0
        assert len(c)==m and -2<c[0][0] and c[-1][1]<2
        for j in range(m-1):
            assert c[j][1]<b[j][0] and b[j][1]<c[j+1][0]
        assert len(a)==len(b)==m-1
        assert -2<a[0][0] and b[-1][1]<2
        for j in range(m-1):
            assert a[j][1]<b[j][0]
            if j: assert b[j-1][1]<a[j][0]


if __name__=="__main__":
    print("actual plus 40 shifted p-adic controls:",anchor())
    print("cubic controls, resonance increases:",generic_cubics())
    print("finite-field antitrace gate checks:",anti_zero_gate())
    real_interlacing()
    print("27 independent rational Sturm interlacing controls")
