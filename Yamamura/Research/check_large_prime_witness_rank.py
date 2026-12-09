from math import gcd, lcm
from itertools import combinations
import sympy as sp

X = sp.Symbol('X')

def resultant_norms(n):
    L = lcm(*range(1, n+1))
    out = {}
    for d in sp.divisors(n)[1:]:
        coeff = [0]*d
        coeff[0] = L
        for j in range(1, n+1):
            coeff[j % d] += L//j
        f = sp.Poly(sp.cyclotomic_poly(d, X), X)
        a = sp.Poly.from_list(coeff[::-1], X).rem(f)
        norm = int(f.resultant(a))
        assert norm > 0
        # Independent determinant of multiplication by A in Z[X]/Phi_d.
        h = f.degree()
        low = [int(f.nth(i)) for i in range(h)]
        v = [int(a.nth(i)) for i in range(h)]
        cols = []
        for _ in range(h):
            cols.append(v)
            u = v[-1]
            v = [0]+v[:-1]
            v = [v[i]-u*low[i] for i in range(h)]
        assert bareiss([list(row) for row in zip(*cols)]) == norm
        out[d] = norm
    return out

def bareiss(a):
    n = len(a)
    sign, prev = 1, 1
    for k in range(n-1):
        if a[k][k] == 0:
            j = next((i for i in range(k+1,n) if a[i][k]),None)
            if j is None:
                return 0
            a[k],a[j] = a[j],a[k]
            sign = -sign
        p = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                q,r = divmod(a[i][j]*p-a[i][k]*a[k][j],prev)
                assert r == 0
                a[i][j] = q
            a[i][k] = 0
        prev = p
    return sign*a[-1][-1]

def strip(a, B):
    exps = {}
    for p in sp.primerange(2,B+1):
        v = 0
        while a % p == 0:
            a //= p
            v += 1
        exps[p] = v
    return a, exps

def rank(rows):
    piv = {}
    for r in rows:
        while r:
            i = r.bit_length()-1
            if i in piv:
                r ^= piv[i]
            else:
                piv[i] = r
                break
    return len(piv)

def signrow(a, primes):
    return sum((pow(a%p,(p-1)//2,p)==p-1)<<i for i,p in enumerate(primes))

def components(a):
    rem = set(range(len(a)))
    out = []
    while rem:
        todo = [min(rem)]
        rem.remove(todo[0]); c = []
        while todo:
            i = todo.pop(); c.append(i)
            new = {j for j in rem if gcd(a[i],a[j])>1}
            rem -= new; todo += sorted(new)
        out.append(c)
    return out

def logbound(a, base):
    k = 0
    while a >= base:
        a //= base; k += 1
    return k

def verify(n, norms, B):
    ds = list(norms)
    residual = [strip(norms[d],B)[0] for d in ds]
    chars = list(sp.primerange(3,B+1))
    rows = [signrow(a,chars) for a in residual]
    # Exact local unit formula, independently checked against direct stripped norms.
    exps = [strip(norms[d],B)[1] for d in ds]
    for i,d in enumerate(ds):
        for k,q in enumerate(chars):
            u = norms[d]//q**exps[i][q]
            bit = int(pow(u%q,(q-1)//2,q)==q-1)
            for p,v in exps[i].items():
                if p != q and v%2:
                    bit ^= int(pow(p%q,(q-1)//2,q)==q-1)
            assert bit == ((rows[i]>>k)&1)
    cuts = []
    for i,a in enumerate(residual):
        prod = 1
        for j,b in enumerate(residual):
            if i != j:
                prod *= b
        cuts.append(gcd(a,prod))
    comps = components(residual)
    bound = 0
    for c in comps:
        best = 0
        for k in range(1,len(c)+1):
            for I in combinations(c,k):
                best = max(best,rank([rows[i] for i in I])-logbound(lcm(*(cuts[i] for i in I)),B+1))
        bound += best
    local_all_square = True
    for p in sp.primerange(2,B+1):
        v = sum(e[p] for e in exps)
        mod = 8 if p==2 else p
        u = 1
        for i,d in enumerate(ds):
            u = u*(norms[d]//p**exps[i][p])%mod
        local_all_square &= v%2==0 and (u==1 if p==2 else pow(u,(p-1)//2,p)==1)
    print(f'n={n}, B={B}, rank={rank(rows)}, components={len(comps)}, cut_bound={bound}, all_local_square={local_all_square}')
    return rank(rows),len(comps),bound,local_all_square

if __name__ == '__main__':
    cases = {25: [(5,(1,2,2,True)),(25,(2,2,2,False))],
             49: [(17,(1,2,2,True)),(49,(2,2,2,False))],
             81: [(81,(4,4,4,False))]}
    for n,checks in cases.items():
        norms = resultant_norms(n)
        for B,expected in checks:
            assert verify(n,norms,B)==expected
    print('PASS: 8 independent integer norm determinants, 5 actual cut certificates')
