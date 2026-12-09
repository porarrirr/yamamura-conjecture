"""Exact trace-support certificates, no integer factorization of resultants.
Python 3.13.5, SymPy 1.14.0. Related #187, #180.
"""
from math import gcd, lcm, prod
import sympy as sp

X = sp.Symbol("X")

def coeff(g):
    L = lcm(*range(1, g))
    c = [L] + [L//k + L//(g-k) for k in range(1,g)] + [L]
    z = gcd(*c)
    return [a//z for a in c]

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

class Nonunit(Exception):
    pass

def monic(a,m):
    a = trim([v%m for v in a])
    if not a:
        return a
    d = gcd(a[-1],m)
    if d != 1:
        raise Nonunit(d)
    return [v*pow(a[-1],-1,m)%m for v in a]

def rem(a,b,m):
    a = trim([v%m for v in a])
    assert b and b[-1]==1
    while len(a)>=len(b):
        k=len(a)-len(b)
        v=a[-1]
        for j,c in enumerate(b):
            a[k+j]=(a[k+j]-v*c)%m
        trim(a)
    return a

def pgcd(a,b,m):
    a,b=monic(a,m),monic(b,m)
    while b:
        a,b=b,monic(rem(a,b,m),m)
    return a

def mul(a,b,D,m):
    if not a or not b:
        return []
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            c[i+j]=(c[i+j]+v*w)%m
    return rem(c,D,m)

def oddpart(n):
    return n//(n&-n)

def split(m,d):
    assert 1<d<m
    a=m
    while (q:=gcd(a,d))>1:
        a//=q
    return [d] if a==1 else [a,m//a]

def tracepoly(g):
    c=coeff(g)
    r=g//2
    a,b=sp.Poly(2,X),sp.Poly(X,X)
    T=sp.Poly(c[r],X)
    for j in range(1,r+1):
        T+=c[r+j]*b
        a,b=b,sp.Poly(X,X)*b-a
    return T.primitive()[1]

def dickson(k,D,m):
    def sub(a,b):
        v=[0]*max(len(a),len(b))
        for i,c in enumerate(a):
            v[i]+=c
        for i,c in enumerate(b):
            v[i]-=c
        return rem(v,D,m)
    a,b=rem([2],D,m),rem([0,1],D,m)
    for bit in bin(k)[2:]:
        aa=sub(mul(a,a,D,m),[2])
        ab=sub(mul(a,b,D,m),[0,1])
        bb=sub(mul(b,b,D,m),[2])
        a,b=(aa,ab) if bit=='0' else (ab,bb)
    return a

def stable_trace(c,g,m):
    D=monic(c,m)
    while len(D)>1:
        z=dickson(g,D,m)
        v=[]
        for a in reversed(D):
            v=mul(v,z,D,m) or [0]
            v[0]=(v[0]+a)%m
            trim(v)
        E=pgcd(D,v,m)
        if E==D:
            break
        D=E
    # Remove all copies of the trace 2; split on nonunit evaluations.
    while len(D)>1:
        a=0
        for b in reversed(D):
            a=(2*a+b)%m
        if a:
            d=gcd(a,m)
            if d>1:
                raise Nonunit(d)
            break
        Q=[]
        a=0
        for b in reversed(D[1:]):
            a=(2*a+b)%m
            Q.append(a)
        D=Q[::-1]
    if len(D)<=1:
        return D
    E=lcm(*(oddpart(g**(2*k)-1) for k in range(1,len(D))))
    v=dickson(E,D,m) or [0]
    v[0]=(v[0]-2)%m
    return pgcd(D,trim(v),m)

def calc(g):
    T=tracepoly(g)
    a,b=sp.Poly(2,X),sp.Poly(X,X)
    for _ in range(1,g):
        a,b=b,sp.Poly(X,X)*b-a
    U=T.compose(b).rem(T.to_field()).clear_denoms(convert=True)[1]
    R=abs(int(T.resultant(U)))
    assert R
    for k in range(2,g+1):
        while (d:=gcd(R,k))>1:
            R//=d
    todo=[R]
    out=[]
    nodes=0
    c=list(map(int,T.all_coeffs()[::-1]))
    while todo:
        m=todo.pop()
        if m==1:
            continue
        nodes+=1
        try:
            D=stable_trace(c,g,m)
        except Nonunit as e:
            todo.extend(split(m,e.args[0]))
            continue
        if len(D)>1:
            out.append((m,D))
    print(g,R.bit_length(),nodes,[(m,len(D)-1) for m,D in out],flush=True)
    return out

def direct(n,p):
    assert p>n and all(p%k for k in range(2,int(sp.integer_nthroot(p,2)[0])+1))
    F=[1]+[pow(k,-1,p) for k in range(1,n+1)]
    return pgcd(pgcd([1]*n,F,p),F[::-1],p)

def main():
    expect={20:(511,624,[]),22:(566,681,[]),24:(728,473,[]),
            26:(829,878,[(27,53),(81,107)]),28:(969,810,[(81,109)])}
    for g in range(20,29,2):
        out=calc(g)
        for m,D in out:
            if len(D)>2:
                assert (g,m,len(D)-1)==(22,41,2)
                assert direct(19,41)==[1]
        M=prod(m for m,D in out)
        qs=list(sp.factorint(g*g-1))
        candidates=[]
        tested=0
        for q in qs:
            n=q
            while n+g<=M:
                tested+=1
                if M%(n+g)==0:
                    candidates.append((n,n+g))
                n*=q
        assert (M.bit_length(),tested,candidates)==expect[g]
        assert all(direct(n,p)==[1] for n,p in candidates)
        print("prime power checks",g,tested,candidates,flush=True)
    assert direct(21,41)==[1,11,1] # known positive control
    print("PASS")

if __name__=="__main__":
    main()
