"""Exact finite controls for square-multiplier averaging and prime selection.
Requires Python 3 and SymPy. Does not verify the analytic theorems.
"""
from itertools import combinations
from math import gcd, isqrt, lcm
from sympy import factorint, n_order, primerange


def chi(a, p):
    t = pow(a % p, (p - 1)//2, p)
    return -1 if t == p-1 else t


def local_controls():
    J = 8
    checked = pairs = residues = 0
    maxbias = (0, 1, 0, 0)
    for p in (503, 1019, 2027, 4007, 5003, 10007, 10039, 20087, 30011, 40009, 50021):
        o = int(n_order(2, p))
        Q = int(max(factorint(p-1)))
        if Q <= J or Q**20 <= p**11 or o % Q or o % (Q*Q) == 0:
            continue
        b = o//Q
        h = pow(2, b*pow(b, -1, Q), p)
        g = 1 if b == 1 else pow(2, Q*pow(Q, -1, b), p)
        assert pow(h, Q, p) == 1 and h != 1 and pow(g, b, p) == 1
        assert h*g % p == 2
        powers = [1]
        for _ in range(1, Q):
            powers.append(powers[-1]*h % p)
        sq = [x*x % Q for x in range(Q)]
        inds = [[a*a*t % Q for t in range(Q)] for a in range(1, J+1)]
        ceilroot = isqrt(p)+1
        for c in range(b):
            u = pow(g, c, p)
            f = [chi(3*(1+u*z), p) for z in powers]
            mean = sum(f[t] for t in sq)
            zero = sum(f[t] == 0 for t in sq)
            assert zero <= 2
            arr = [[f[t] for t in ix] for ix in inds]
            assert all(sum(row[t] for t in sq) == mean for row in arr)
            scores = [sum(row[t] for row in arr) for t in range(Q)]
            moment = sum(x*x for x in scores)
            pulled = sum(scores[t]**2 for t in sq)
            assert pulled <= 2*moment
            assert (J*mean)**2 <= Q*pulled
            for a, d in combinations(range(J), 2):
                v = sum(x*y for x,y in zip(arr[a],arr[d]))
                assert abs(v) <= ((a+1)**2+(d+1)**2+1)*ceilroot+1
                pairs += 1
            assert moment <= J*Q + J*(J-1)*((2*J*J+1)*ceilroot+1)
            # Exact CRT exponent identity for each x and base component.
            for x in range(Q):
                s = x if b == 1 else c + b*((x-c)*pow(b,-1,Q)%Q)
                assert pow(2,s*s,p) == pow(g,c*c,p)*powers[x*x%Q]%p
            if abs(mean)*maxbias[1] > maxbias[0]*Q:
                maxbias = (abs(mean),Q,p,c)
            checked += 1
            residues += Q
        print('local',p,Q,b)
    assert checked >= 5
    print('local cosets',checked,'pair sums',pairs,'residues',residues,'max bias',maxbias)


def select_controls():
    P = 2_000_000
    k = 8
    e = 4*k
    ps = [p for p in primerange(19*P//20, P+1) if 50*p**e >= 37*P**e]
    eligible = []
    for p in ps:
        Q = int(max(factorint(p-1)))
        if Q**20 <= P**11 or pow(2,(p-1)//Q,p) == 1:
            continue
        assert (p-1)%(Q*Q) != 0
        eligible.append((p,Q))
    chosen = []
    for p,Q in eligible:
        if any(Q == t for _,t in chosen):
            continue
        chosen.append((p,Q))
        if len(chosen) == k:
            break
    assert len(chosen)==k
    for p,Q in chosen:
        assert 2*p**e <= 2*P**e and 200*(p**e)*3 > 441*P**e
        assert all((p2-1)%Q != 0 for p2,_ in chosen if p2!=p)
    print('selection',len(ps),'eligible',len(eligible),'chosen',chosen)


def crt_controls():
    rows = []
    for p in primerange(7,200):
        o = int(n_order(2,p))
        for Q,a in factorint(o).items():
            if Q>2 and a==1:
                rows.append((p,int(Q),o))
    for (p,Q,o),(p2,Q2,o2) in combinations(rows,2):
        if p==p2 or o2%Q==0 or o%Q2==0:
            continue
        M0=lcm(2,o//Q,o2//Q2)
        M=lcm(2,o,o2)
        if M>10000 or min(Q,Q2)<5:
            continue
        assert M==M0*Q*Q2
        for c in range(1,M0,2):
            ss=range(c,M,M0)
            a=[chi(3*(1+pow(2,s*s,p)),p)!=-1 for s in ss]
            b=[chi(3*(1+pow(2,s*s,p2)),p2)!=-1 for s in ss]
            assert sum(x and y for x,y in zip(a,b))*len(a)==sum(a)*sum(b)
        print('CRT',p,Q,o,p2,Q2,o2,'period',M)
        return
    raise AssertionError('no CRT pair')


def cofactor_controls():
    from collections import defaultdict
    from fractions import Fraction
    P=2_000_000; e=32
    groups=defaultdict(list)
    for p in primerange(19*P//20,P+1):
        if 50*p**e<37*P**e: continue
        Q=int(max(factorint(p-1)))
        if Q**20>P**11 and pow(2,(p-1)//Q,p)!=1:
            groups[(p-1)//Q].append((p,Q))
    t=max(groups,key=lambda t: t*len(groups[t]))
    rows=groups[t]
    assert len({Q for _,Q in rows})==len(rows)
    assert all((p-1)==t*Q and int(n_order(2,p))%Q==0 for p,Q in rows)
    print('weighted cofactor bin',t,len(rows),'t*M',t*len(rows))
    # Small exact sieve with common t=2, safe primes p=2Q+1.
    rows=[(p,int((p-1)//2)) for p in primerange(23,250)
          if len(factorint((p-1)//2))==1 and list(factorint((p-1)//2).values())==[1]
          and pow(2,2,p)!=1]
    N=100000; D=isqrt(N)
    for c in (1,3):
        allowed={Q:{j for j in range(Q) if chi(3*(1+pow(2,(c+4*j)**2,p)),p)!=-1}
                 for p,Q in rows}
        weights={Q:Fraction(Q-len(A),len(A)) for Q,A in allowed.items()}
        assert all(len(A)*3<=2*Q for Q,A in allowed.items())
        terms=[(1,Fraction(1))]
        for Q,w in weights.items():
            terms += [(d*Q,v*w) for d,v in terms if d*Q<=D]
        G=sum(v for d,v in terms)
        survivors=sum(all(j%Q in A for Q,A in allowed.items()) for j in range(N))
        assert survivors*G<=N+D*D
        print('finite sieve',c,'moduli',len(rows),'terms',len(terms),'survivors',survivors,'bound',float((N+D*D)/G))


if __name__=='__main__':
    local_controls()
    select_controls()
    crt_controls()
    cofactor_controls()
