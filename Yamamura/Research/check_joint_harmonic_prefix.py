"""Exact collision and stable digit tests, using python-flint and SymPy."""
from itertools import combinations
from math import lcm, isqrt
from flint import nmod_poly
from sympy import primerange, factorint


def prefix(p, P):
    X = nmod_poly([0, 1], p)
    h, power = X*0, X % P
    out = [h]
    for i in range(1, p):
        h += pow(i, -1, p)*power
        out.append(h)
        power = power*X % P
    return out


def has_odd_order(p, P):
    d = p**P.degree()-1
    return nmod_poly([0,1],p).pow_mod(d//(d & -d),P) == 1


def order(p, P):
    X = nmod_poly([0, 1], p)
    d = p**P.degree()-1
    for q in factorint(d):
        while d % q == 0 and X.pow_mod(d//q, P) == 1:
            d //= q
    return d


def teich(p, P, k):
    M = p**k
    Q = nmod_poly(list(map(int, P.coeffs())), M)
    X = nmod_poly([0, 1], M)
    z = X.pow_mod(p**(P.degree()*(k-1)), Q)
    assert z.pow_mod(p**P.degree()-1, Q) == 1
    return z, Q


def second_cells(p, b, P):
    z, Q = teich(p, P, 2)
    y = z.pow_mod(p**(P.degree()-1), Q)
    v = sum(pow(i,-1,p*p)*z.pow_mod(i,Q) for i in range(1,b+1))
    w = y*0
    step = y
    for j in range(1,p):
        w += p*pow(j,-1,p)*step
        step = step*y % Q
    Y=step
    B=y*0+1
    C=y*0
    for _ in range(b):
        C+=B
        B=B*Y % Q
    v += w*C % Q
    out = {0} if v == 0 else set()
    step=B
    for r in range(1,p):
        step = step*y % Q
        v += p*pow(r,-1,p)*step
        if v == 0:
            out.add(r)
    return out


def check_pairs(p, P):
    h = prefix(p, P)
    d = P.degree()
    assert max(sum(v == w for w in h) for v in h) <= p//(d+2)+1
    coll = 0
    for L in range(1,p):
        targets = [r for r in range(p-L) if h[r] == h[r+L]]
        coll += len(targets)
        assert len(targets) <= max(0,min(L-d,p-L))
        if L == d+1:
            c = int(P[d-1])
            assert all((c-1)*(r+d)%p == 1 for r in targets)
    return coll


def direct(p, n, e, P, k=2):
    z, Q = teich(p, P, k)
    w = z*0+p**e
    for t in range(k):
        a=z.pow_mod(p**(e-t),Q)
        wj=a
        for j in range(1,n//p**(e-t)+1):
            if j%p:
                w += p**t*pow(j,-1,p**(k-t))*wj
            wj=wj*a % Q
    return w


def scalar_norm(p, P, A):
    B=A.pow_mod((p**P.degree()-1)//(p-1),P)
    assert B.degree()<=0
    return int(B[0])


def whole_class(p,b,s,e):
    n=s*s
    X=nmod_poly([0,1],p)
    H=sum(pow(j,-1,p)*X**(j-1) for j in range(1,b+1))
    factors=H.factor()[1]
    marked=[P for P,_ in factors if P != X-1 and X.pow_mod(n,P)==1]
    P0=X*0+1
    for P in marked:
        P0*=P
    d=n-1-P0.degree()
    C=(-1)**(d*b)*pow(b,-d,p)*pow(int(P0[0]),-1,p)
    for P,m in factors:
        if P in marked:
            D=(X-1)*P0.derivative()
            T=n*X.pow_mod(n-1,P)*D.pow_mod(p**P.degree()-2,P)%P
        elif P == X-1:
            T=n*P0.pow_mod(p**P.degree()-2,P)%P
        else:
            T=(X.pow_mod(n,P)-1)*((X-1)*P0).pow_mod(p**P.degree()-2,P)%P
        C=C*pow(scalar_norm(p,P,T),m,p)%p
    assert C
    vals=[]
    for P in marked:
        k=2
        w=direct(p,n,e,P,k)
        while w==0 and k<4:
            k+=1
            w=direct(p,n,e,P,k)
        assert w!=0
        a=min(next(i for i in range(k) if int(c)%p**(i+1)) for c in w.coeffs() if c)
        W=nmod_poly([int(c)//p**a for c in w.coeffs()],p)
        C=C*scalar_norm(p,P,W)%p
        vals.append((list(map(int,P.coeffs())),a))
    V=sum((len(P)-1)*v for P,v in vals)
    return vals,V,C,pow(C,(p-1)//2,p)


def anchor(p, b, r, P, R, ordP, ordR):
    o = lcm(ordP,ordR)
    step = 1
    for q,f in factorint(o).items():
        step *= q**((f+1)//2)
    for e in range(2,17):
        L,H = (b*p+r)*p**(e-1), (b*p+r+1)*p**(e-1)
        lo = isqrt(L-1)+1
        a = (lo+step-1)//step | 1
        while (s:=a*step)**2 < H:
            K = (s*s).bit_length()-1
            if s%p and 3*(1<<K)<=2*s*s and 4*s*s<7*(1<<K):
                assert direct(p,s*s,e,P)==direct(p,s*s,e,R)==0
                return s,e
            a += 2
    return None


def main():
    checks=coll=both=0
    examples = []
    for p in primerange(5,500):
        X=nmod_poly([0,1],p)
        H=X*0
        for b in range(1,min(p, max(25,100 if p<=197 else 25))):
            H+=pow(b,-1,p)*X**(b-1)
            if b<3: continue
            factors=[P for P,_ in H.factor()[1] if P!=X-1 and P[0]!=0]
            if p<=79 and b<=12:
                for P in factors + [P*R for P,R in combinations(factors,2)]:
                    coll += check_pairs(p,P)
                    checks+=1
            active=[(P,second_cells(p,b,P)) for P in factors if P.degree()<=3 and has_odd_order(p,P)]
            for (P,U),(R,V) in combinations(active,2):
                both+=1
                for r in sorted(U&V):
                    o,v=order(p,P),order(p,R)
                    a=anchor(p,b,r,P,R,o,v)
                    if a:
                        examples.append((p,b,r,P.coeffs(),R.coeffs(),o,v,a))
    print("checked joint algebras:",checks,"collisions:",coll,"active pairs:",both)
    print("actual double deep Q3 anchors:",examples)
    assert checks==816 and coll==4434 and both==593 and len(examples)==2
    for p,b,r,_,_,_,_,(s,e) in examples:
        report=whole_class(p,b,s,e)
        assert report[1:]==(6,31,46 if p==47 else 1)
        assert sorted(v for _,v in report[0])==[1,1,2,2]
        print("whole class",p,b,s,e,report,flush=True)
    for p,s,e,negative in [(13,315,4,True),(71,10045,4,True),(71,81305,5,False)]:
        _,v,_,chi=whole_class(p,3,s,e)
        assert ((v%2!=0) or (chi==p-1))==negative

if __name__=="__main__":
    main()
