"""Finite checks for the short-window variable-prime sieve. Requires SymPy.
These test the finite algebra, not the asymptotic prime-selection theorem.
"""
from math import isqrt, gcd, lcm
from sympy import primerange, factorint, n_order, Poly, Symbol


def evaluate(coeff, t):
    a = 0
    for x in reversed(coeff):
        a = a*t + x
    return a


def chi(x, p):
    z = pow(x % p, (p-1)//2, p)
    return -1 if z == p-1 else z


def check_moments():
    tables = checks = good = nonvacuous = 0
    polys = [(0,0,1), (1,4), (1,0,4), (1,-4,0,4), (1,0,0,0,4)]
    for p in [342347, *primerange(1000, 30000)]:
        f = factorint(p-1)
        Q = max(f)
        small = [r for r in f if 11 <= r < Q and f[r] == 1]
        if Q*Q <= p or not small or f[Q] != 1:
            continue
        order = int(n_order(2,p))
        if Q == 2 or order % Q:
            continue
        for r in small:
            if order % r:
                continue
            g, h = pow(2,order//r,p), pow(2,order//Q,p)
            H = [pow(h,j,p) for j in range(Q)]
            assert len(set(H)) == Q
            for coeff in polys:
                d = len(coeff)-1
                for units in (False,True):
                    V = set(evaluate(coeff,t)%r for t in range(int(units),r))
                    L = len(V)
                    assert d*L >= r-int(units)
                    if L < 4: continue
                    gs = [pow(g,v,p) for v in V]
                    # Test two cosets, whether distinct or not.
                    for u in (1,2):
                        S = bad = 0
                        for x in H:
                            vals = [chi(3*(1+u*x*v),p) for v in gs]
                            W = sum(vals)
                            S += W*W
                            if 2*abs(W)>L:
                                bad += 1
                            else:
                                assert 8*min(vals.count(1),vals.count(-1)) >= L
                                good += 1
                        B = 2*(isqrt(p)+1)+1
                        assert S <= Q*L + L*(L-1)*B
                        assert bad*L*L <= 4*S
                        nonvacuous += 4*Q*L+4*L*(L-1)*B < Q*L*L
                        tables += 1
                        checks += Q
            if tables >= 400:
                print('moment tables',tables,'coset elements',checks,'good',good,'nonvacuous bounds',nonvacuous)
                return
    print('moment tables',tables,'coset elements',checks,'good',good,'nonvacuous bounds',nonvacuous)


def check_resultants():
    x = Symbol('x')
    total = witnesses = 0
    for p in (5,7,11,13,17,19,23,29,31):
        for e in (1,2):
            q = p**e
            for n in range(2*q+(1-2*q)%4,min(3*q,350),4):
                if n%p==0: continue
                if total>=150: break
                A=[0]*(n+1)
                for k in range(1,n+1):
                    u=k; v=0
                    while u%p==0: u//=p;v+=1
                    if v==e: A[k]=pow(u,-1,p)
                G=Poly.from_list([1]*n,x,modulus=p)
                R=int(G.resultant(Poly.from_list(A[::-1],x,modulus=p)))%p
                pred=(pow(2,n,p)+1)*pow(3*pow(2,n-1,p),-1,p)%p
                assert R==pred,(p,e,n,R,pred)
                total+=1; witnesses+=chi(n*R,p)==-1
    print('direct resultants',total,'nonsquare witnesses',witnesses)


def check_period():
    # Small illustrative primes, not intended to satisfy the asymptotic moment bound.
    ps=(23,47); orders=tuple(int(n_order(2,p)) for p in ps)
    M=lcm(4,*ps,*orders)
    coeff=(1,4,4)
    def signature(t):
        n=evaluate(coeff,t)
        return tuple(chi(3*n*(pow(2,n,p)+1),p) if n%p else 0 for p in ps)
    assert all(signature(t)==signature(t+M) for t in range(1,500))
    assert M==lcm(4,23,47,11,23)
    # For each residue, exact moving-window count differs from H/M by <=1.
    for T,H in [(99,123),(12345,2*M+19),(17,3*M-1)]:
        counts=[0]*M
        for t in range(T,T+H): counts[t%M]+=1
        assert all(abs(M*c-H)<=M for c in counts)
        assert sum(c for r,c in enumerate(counts) if gcd(r,M)==1)==sum(gcd(t,M)==1 for t in range(T,T+H))
    print('period',M,'translation checks',499,'window checks',3)


if __name__=='__main__':
    check_moments();check_resultants();check_period()
