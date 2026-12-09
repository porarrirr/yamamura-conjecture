"""Exact finite controls for the relative-Kummer private-order sieve.
Requires SymPy; not a test of the analytic prime-distribution theorems.
"""
from itertools import combinations
from math import gcd, isqrt, lcm
from fractions import Fraction
from sympy import Poly, Symbol, factorint, n_order, primerange


def sign(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1)//2, p) == 1 else -1


def split_controls():
    # Count roots directly, independently of the order test.
    total = missing = 0
    for r in primerange(3, 44):
        for p in primerange(5, 4001):
            if (p-1) % r or (p-1) % (r*r) == 0:
                continue
            order = int(n_order(2, p))
            roots = sum(pow(x, r, p) == 2 for x in range(p))
            assert roots in (0, r)
            assert (order % r == 0) == (roots == 0)
            assert (roots == r) == (pow(2, (p-1)//r, p) == 1)
            total += 1
            missing += roots == r
    print('Kummer split controls', total, 'split', missing)


def select():
    P = 2_000_000
    rs = (23, 29, 31, 37)  # small finite controls, not asymptotic r range
    e = 4*len(rs)
    # Exact test p >= P * (37/50)^(1/e).
    ps = [p for p in primerange(19*P//20, P+1)
          if 50*p**e >= 37*P**e]
    chosen = []
    for r in rs:
        ap = [p for p in ps if (p-1)%r == 0]
        exact = [p for p in ap if (p-1)%(r*r)]
        missing = [p for p in exact if pow(2,(p-1)//r,p)==1]
        candidates = []
        for p in exact:
            Q = max(factorint(p-1))
            if Q**20 <= P**11 or pow(2,(p-1)//Q,p)==1 or p in missing:
                continue
            if any((p-1)%t==0 for t in rs if t!=r):
                continue
            if any(Q==q for _,_,q,_ in chosen):
                continue
            order = int(n_order(2,p))
            assert order%(r*Q)==0 and (p-1)%(Q*Q)!=0
            assert 2*p**e <= 2*P**e and 3*p**e > Fraction(21,20)**2*2*P**e
            candidates.append((p,r,Q,order))
        assert candidates
        best = max(candidates,key=lambda a:a[2])
        chosen.append(best)
        print('selection',r,len(ap),len(exact),len(missing),len(candidates),best)
    for (p,r,Q,o),(p2,r2,Q2,o2) in combinations(chosen,2):
        assert gcd(r*Q,r2*Q2)==1 and gcd(r*Q,p2-1)==1 and gcd(r2*Q2,p-1)==1
    return chosen


def local_controls(chosen):
    total = 0
    for p,r,Q,order in chosen:
        b = order//(r*Q)
        h = pow(2,(order//Q)*pow(order//Q,-1,Q),p)
        g = pow(2,(order//r)*pow(order//r,-1,r),p)
        assert pow(h,Q,p)==1 and h!=1 and pow(g,r,p)==1 and g!=1
        w = [pow(g,t*t%r,p) for t in range(r)]
        assert sum(w.count(v)**2 for v in set(w))==2*r-1
        squares = bytearray(p)
        for z in range(1,(p+1)//2):
            squares[z*z%p]=1
        # tab[z] is chi(3(1+z))+1, so zero, positive, negative remain distinct.
        tab = bytearray(p)
        for z in range(p):
            a = 3*(1+z)%p
            tab[z] = 1 if a==0 else 2*squares[a]
        for s0 in range(b):
            u = 1 if b==1 else pow(2,(order//b)*pow(order//b,-1,b)*s0*s0,p)
            c=u
            scores=[]
            zeros=[]
            for j in range(Q):
                row=[tab[c*v%p] for v in w]
                scores.append(sum(row)-r)
                zeros.append(row.count(1))
                c=c*h%p
            assert c==u
            ceilroot=isqrt(p)+1
            assert sum(v*v for v in scores) <= (2*r-1)*Q+(r*r-2*r+1)*(2*ceilroot+1)
            pulled=[scores[x*x%Q] for x in range(Q)]
            zer=sum(zeros[x*x%Q] for x in range(Q))
            assert sum(v*v for v in pulled)<=2*sum(v*v for v in scores)
            assert zer<=2*r
            fail=(r*Q+sum(pulled)+zer)//2
            assert 2*fail==r*Q+sum(pulled)+zer
            assert 3*fail<=2*r*Q  # finite sample, not inferred from asymptotic bounds
            print('local',p,r,Q,b,s0,'fail',fail,'total',r*Q,'zeros',zer)
            total+=r*Q
    print('local square-residue pairs',total)


def crt_control():
    rows=[]
    for p in primerange(7,300):
        o=int(n_order(2,p))
        fs=[int(q) for q,a in factorint(o).items() if q>2 and a==1]
        if len(fs)==2:
            r,Q=fs
            rows.append((p,r,Q,o))
    for a,b in combinations(rows,2):
        p,r,Q,o=a; p2,r2,Q2,o2=b
        if gcd(r*Q,p2-1)!=1 or gcd(r2*Q2,p-1)!=1 or lcm(2,o,o2)>100000:
            continue
        M0=lcm(2,o//(r*Q),o2//(r2*Q2))
        M=lcm(2,o,o2)
        for s0 in range(1,M0,2):
            vals=[s for s in range(s0,M,M0)]
            f1=[sign(3*(1+pow(2,s*s,p)),p)!=-1 for s in vals]
            f2=[sign(3*(1+pow(2,s*s,p2)),p2)!=-1 for s in vals]
            assert sum(x and y for x,y in zip(f1,f2))*len(vals)==sum(f1)*sum(f2)
        print('CRT pair',a,b,'period',M,'common',M0)
        return
    raise AssertionError('no CRT pair')


def resultant_controls():
    x=Symbol('x')
    count=ram=0
    for s in list(range(3,20,2))+[55]:
        n=s*s
        for p in primerange(5,80):
            q=1
            while q*p<=n:
                q*=p
            if not (2*q<=n<3*q) or q==1:
                continue
            if s==55 and p!=11:
                continue
            coeff=[q%p]
            for k in range(1,n+1):
                d=gcd(q,k)
                coeff.append((q//d)*pow(k//d,-1,p)%p)
            A=Poly.from_list(coeff[::-1],x,modulus=p)
            G=Poly.from_list([1]*n,x,modulus=p)
            z=int(G.resultant(A))%p
            target=(pow(2,-(n-1),p)*(1+pow(2,n,p))*pow(3,-1,p))%p
            assert z==target,(n,p,z,target)
            count+=1
            ram+=s%p==0
    print('direct resultants',count,'ramified',ram)


if __name__=='__main__':
    # Uniform numerical margin for log P >= 616 r log r.
    assert Fraction(600*616,1000**2)<1
    split_controls()
    local_controls(select())
    crt_control()
    resultant_controls()
