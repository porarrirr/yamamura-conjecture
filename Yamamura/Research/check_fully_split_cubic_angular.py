#!/usr/bin/env python3
"""Test signed same-conductor harmonic pairs at p=kn+1 above n."""
import argparse
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt

from flint import nmod_poly as Poly, fmpz_poly
from sympy import Matrix, factorint, isprime, primerange, primitive_root

# Already certified in #465. Coordinates use SymPy's least primitive root.
SEEDS = {31: (-1, -1, 0), 43: (-4, -3, -3), 109: (-1, -1, 0),
         127: (-3, -1, -2), 157: (-15, -12, -11),
         223: (-3, -1, -2), 229: (-3, -3, -2)}


def det(a):
    (b,c,d),(e,f,g),(h,i,j) = a
    return b*(f*j-g*i)-c*(e*j-g*h)+d*(e*i-f*h)


def mark_at(v, q, p):
    w = next(y for r in range(2,p) if (y := pow(r,(p-1)//q,p)) != 1)
    wvals = [pow(w,i,p) for i in range(q)]
    label, groups, gamma, _, norm = v
    if norm % p == 0:
        return (0,0,0), {}
    eta = [sum(wvals[a] for a in z) % p for z in groups]
    g = [sum(eta[(i+j)%3]*gamma[i] for i in range(3)) % p for j in range(3)]
    assert all(g) # norm is a power of two, p odd
    bits = [int(pow(x,(p-1)//2,p) == p-1) for x in g]
    beta = tuple(bits[j]^bits[(j+1)%3] for j in range(3))
    return beta, {wvals[i]:label[i] for i in range(1,q)}


def lll_gamma(q, tab, z, test):
    """Find a small exact power-of-2 norm by reducing a dyadic ideal lattice."""
    shift = isqrt(q)
    for k in range(1, 40):
        M = 1 << k
        if k % 2:
            i = next(j for j in range(3) if z[j]%2)
            x = pow(z[i], -1, M)
            rows = []
            for j in range(3):
                row = [0]*3
                row[j] = M if i==j else 1
                if j!=i:
                    row[i] = (-x*z[j])%M
                rows.append(row)
            B = Matrix(rows)
            metric = Matrix([[1,shift,0,-shift],[1,-shift,shift,0],
                             [1,0,-shift,shift]])
            _, U = (B*metric).lll_transform()
            reduced = U*B
            for w in product(range(-2,3), repeat=3):
                v = tuple(int(sum(w[j]*reduced[j,i] for j in range(3))) for i in range(3))
                if test(v):
                    return v
        # Lift the chosen evaluation hom from Z/2^k to Z/2^(k+1).
        P = M*2
        new = [w for a in product((0,1), repeat=3)
               if sum(w := tuple(z[i]+M*a[i] for i in range(3)))%P==P-1
               and all((w[i]*w[j]-sum(w[t]*v[t] for t in range(3)))%P==0
                       for (i,j),v in tab.items())]
        assert len(new)==1
        z=new[0]
    return None


def rank_mod(rows, p):
    A = [[v%p for v in row] for row in rows]
    rank = 0
    for j in range(3):
        i = next((i for i in range(rank,3) if A[i][j]), None)
        if i is None:
            continue
        A[i],A[rank]=A[rank],A[i]
        inv = pow(A[rank][j],-1,p)
        A[rank] = [v*inv%p for v in A[rank]]
        for k in range(rank+1,3):
            f=A[k][j]
            A[k]=[(x-f*y)%p for x,y in zip(A[k],A[rank])]
        rank+=1
    return rank


@cache
def field_data(q):
    assert q%6 == 1 and pow(2,(q-1)//3,q) == 1
    g = pow(int(primitive_root(q)),(q-1)//3,q)
    group = {pow(g,j,q):j for j in range(3)}
    label = [3]+[group[pow(a,(q-1)//3,q)] for a in range(1,q)]
    groups = [[a for a in range(1,q) if label[a]==j] for j in range(3)]
    tab = {}
    pol = [fmpz_poly([int(x == i) for x in label]) for i in range(3)]
    for i, j in product(range(3), repeat=2):
        w = pol[i]*pol[j]
        t = [int(w[a]+w[a+q]) for a in range(q)]
        assert all(len({t[a] for a in c}) == 1 for c in groups)
        tab[i,j] = [t[c[0]]-t[0] for c in groups]

    def mult(v):
        return [[sum(v[i]*tab[i,j][k] for i in range(3)) for j in range(3)]
                for k in range(3)]

    def tr(v):
        m = mult(v)
        return sum(m[i][i] for i in range(3))

    assert det([[tr(tab[i,j]) for j in range(3)] for i in range(3)]) == q*q
    points = [z for z in product((0,1),repeat=3) if sum(z)%2 == 1 and
              all(sum(a*b for a,b in zip(z,v))%2==z[i]*z[j]
                  for (i,j),v in tab.items())]
    assert len(points) == 3

    def test(v):
        m = mult(v)
        a = abs(det(m))
        if not a or a&(a-1) or (a.bit_length()-1)%2 != 1:
            return False
        return sum(sum(x*y for x,y in zip(z,v))%2 == 0 for z in points) == 1

    gamma = SEEDS.get(q)
    if gamma is None:
        # Translation by a rational integer shifts all three coefficients.
        gamma = next((v for d in range(-7,8) for e in range(-7,8)
                      for k in range(-35,36) if test(v := (k,k+d,k+e))), None)
    if gamma is None:
        gamma = lll_gamma(q,tab,points[0],test)
    def square_ideal_test(v):
        m=mult(v)
        a=abs(det(m))
        if not a:
            return False
        e=(a & -a).bit_length()-1
        h=a>>e
        if not e%2 or h==1 or isqrt(h)**2!=h or rank_mod(m,2)!=2:
            return False
        for ell, v_ell in factorint(h).items():
            if ell==q:
                if v_ell%2:
                    return False
            elif label[ell%q]!=0:
                if v_ell%6:
                    return False
            elif rank_mod(m,ell)!=2 or v_ell%2:
                return False
        return True

    if gamma is None:
        gamma = next((v for d in range(-8,9) for e in range(-8,9)
                      for k in range(-60,61) if square_ideal_test(v:=(k,k+d,k+e))), None)
    if gamma is None:
        return None
    assert test(gamma) or square_ideal_test(gamma)
    places = [next(z for z in points if
                   sum(gamma[i]*z[(i+j)%3] for i in range(3))%2 == 0)
              for j in range(3)]
    assert len(set(places)) == 3
    return label, groups, gamma, places, abs(det(mult(gamma)))


def contrast(data, s, q):
    label, groups, gamma, places, _ = data
    slots = {0,label[3]} if label[3] != 0 else set()
    for r in factorint(s):
        if r not in (3,q):
            shift = -label[r%q]
            slots ^= {(j+shift)%3 for j in slots}
    tau = [sum(z[i] for i in slots)%2 for z in places]
    return tuple(tau[j]^tau[(j+1)%3] for j in range(3))


def station_mask(n,p):
    a = [1]*(n+1)
    for i in range(2,n+1):
        a[i] = -(p//i)*a[p%i]%p
    F = Poly(a,p)
    X = Poly([0,1],p)
    B = F.gcd(X**n-1)
    if B(1) == 0:
        B //= X-1
    return F, None, B


def actual_order(z,n,p,ps):
    e = n
    for q in ps:
        while e%q==0 and pow(z,e//q,p)==1:
            e //= q
    return e


def digit(n,p,z):
    M = p*p
    # Any representative of the mod-p root gives the same p² harmonic
    # value when F'_n(z)=0. Use the integer residue itself here.
    h = 0
    top = n
    while top:
        lo = max(0,top-8192)
        prefix = [1]
        for j in range(lo+1,top+1):
            prefix.append(prefix[-1]*j%M)
        t = pow(prefix[-1],-1,M)
        for j in range(top,lo,-1):
            h = (h+prefix[j-lo-1]*t)*z%M
            t = t*j%M
        top = lo
    a = (h+1)%M
    assert a%p == 0
    return a//p


def check_pair(s,q,p,field,regular=None, carry=None, binary=None):
    n = s*s
    assert isprime(p) and s%q==0 and p>n and (p-1)%n==0
    k = n.bit_length()-1
    assert 6*(1<<k) <= 4*n < 7*(1<<k)
    contrast_bits = contrast(field,s,q)
    beta, qlabels = mark_at(field,q,p)
    if not any(contrast_bits) or not any(beta):
        return 'unmarked-field', None
    if carry is None:
        F,G,B = regular if regular else station_mask(n,p)
        if B.degree() != 2:
            return 'count'+str(B.degree()), None
        roots = sorted(int(r) for r,m in B.roots() if m==1)
    else:
        comp, roots = carry
    assert len(roots)==2
    ords = [actual_order(z,n,p,factorint(s)) for z in roots]
    d = ords[0] if ords[0]==ords[1] else tuple(ords)
    labs = [qlabels[pow(z,o//q,p)] if o%q==0 else None
            for z,o in zip(roots,ords)]
    A = [sum(beta[(j+l)%3] for l in labs if l is not None)%2 for j in range(3)]
    if not any(a*b for a,b in zip(A,contrast_bits)):
        return 'unmarked-pair', (roots,d,labs,A,contrast_bits)
    if binary:
        from subprocess import check_output
        digs = list(map(int,check_output([binary,'--depth',str(n),str(p),*map(str,roots)],text=True).split()))
    else:
        digs = [digit(n,p,z) for z in roots]
    if not all(digs):
        return 'deep', (roots,d,labs,digs)
    if carry is None:
        C = (G if G is not None else Poly([1]*n,p))//B
        cor = int(C.resultant(F))
    else:
        cor = comp
    un = cor*digs[0]*digs[1]%p
    assert un
    euler = pow(un,(p-1)//2,p)
    detail = {'s':s,'n':n,'p':p,'q':q,'gamma':field[2],'d':d,
              'roots':roots,'labels':labs,'contrast':contrast_bits,'marks':A,
              'digits':digs,'complement':cor,
              'unit':un,'square':euler==1}
    return ('signed-pair' if isinstance(d,int) else 'signed-cross-pair'), detail


def scan(max_s, max_q, max_m, min_s=3, fast=None, max_p=500000000, relaxed_only=False, pure_only=False):
    assert not (relaxed_only and pure_only)
    data = {}
    for q0 in primerange(7,max_q+1):
        q = int(q0)
        if q%6==1 and pow(2,(q-1)//3,q)==1 and pow(3,(q-1)//3,q)!=1:
            f = field_data(q)
            if f:
                relaxed = bool(f[4] & (f[4]-1))
                if (not relaxed_only or relaxed) and (not pure_only or not relaxed):
                    data[q] = f
    print('certified fields',[(q,f[2],f[4]) for q,f in data.items()],flush=True)
    cases = []
    for s in range(min_s|1,max_s+1,2):
        n = s*s
        k = n.bit_length()-1
        if not 6*(1<<k) <= 4*n < 7*(1<<k):
            continue
        qs = [q for q,f in data.items() if s%q==0 and any(contrast(f,s,q))]
        if qs:
            cases.append((s,qs))
    print('eligible roots',len(cases),flush=True)
    stats = Counter()
    for m in range(2,max_m+1,2):
        for s,qs in cases:
            n=s*s
            p=m*n+1
            if p > max_p or not isprime(p):
                continue
            stats['primes'] += 1
            potential = [q for q in qs if any(mark_at(data[q],q,p)[0])]
            if not potential:
                stats['prefilter']+=1
                continue
            if fast:
                from subprocess import check_output
                count, comp, *roots = map(int, check_output([fast, str(n), str(p)], text=True).split())
                assert count == len(roots)
                if count != 2:
                    stats['degree'+str(count)] += 1
                    continue
            fgb = station_mask(n,p) if not fast or n<=4000000 else None
            if not fast and fgb[2].degree() != 2:
                stats['degree'+str(fgb[2].degree())] += 1
                continue
            if fast and fgb is not None:
                assert sorted(int(r) for r,_ in fgb[2].roots()) == roots
            print('pair candidate',s,p,qs,flush=True)
            for q in potential:
                kind, detail = check_pair(s,q,p,data[q],fgb, None if fgb is not None else (comp,roots), fast if fgb is None else None)
                stats[kind] += 1
                print(kind,detail,flush=True)
                if fast and kind in ('signed-pair','signed-cross-pair'):
                    assert detail['complement']==comp
                if kind in ('signed-pair','signed-cross-pair') and detail['square']:
                    print('FOUND',detail,stats,flush=True)
                    return
        print('completed multiplier',m,stats,flush=True)


def relaxed_seed3823():
    """Complete exact low-prime support filter for the relaxed q=3823 cut."""
    q=3823
    n=q*q
    t=1<<(n.bit_length()-1)
    assert 6*t<=4*n<7*t
    data=field_data(q)
    assert data[2] == (55,51,54) and data[4] == 84872
    dyad=contrast(data,q,q)
    assert any(dyad)
    labels=data[0]
    primitive=int(primitive_root(q))
    orders=[0]*q
    y=1
    for e in range(q-1):
        orders[y]=(q-1)//gcd(e,q-1)
        y=y*primitive%q
    ps=bytearray(b'\1')*(n+1)
    ps[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if ps[p]:
            ps[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    counts=Counter()
    hits=[]
    for p in range(3,n+1,2):
        if not ps[p] or p==q or labels[p%q]!=0:
            continue
        counts['E-split']+=1
        f=orders[p%q]
        if f%2==0:
            counts['conjugation']+=1
            continue
        scale=p
        while scale*p<=n:
            scale*=p
        m=n//scale
        if f>=m:
            counts['lower-degree']+=1
            continue
        H=Poly([pow(j,-1,p) for j in range(1,m+1)],p)
        X=Poly([0,1],p)
        for d in (q,q*q):
            if d==q*q and (f if pow(p,f,d)==1 else q*f)>=m:
                counts['upper-degree']+=1
                continue
            counts['gcd']+=1
            mask=H.gcd(X.pow_mod(d,H)-1)
            if mask(1)==0:
                mask//=X-1
            if mask.degree()>0:
                hits.append((p,d,[int(x) for x in mask.coeffs()]))
    print('relaxed seed', n, 'dyadic contrast',dyad,'counts',counts,'hits',hits,flush=True)
    assert not hits, 'nonempty low support would require additional local arithmetic'
    # An independent small-prime witness for the rational discriminant,
    # not used in the signed above-degree forcing argument.
    p=11
    assert 11**6 <= n < 11**7 and n//11**6==8
    H=Poly([8*pow(j,-1,p)%p for j in range(1,9)],p)
    X=Poly([0,1],p)
    def pow_sum(e):
        if e==1:
            return X%H,Poly([1],p)
        a,b=pow_sum(e//2)
        aa,bb=(a*a)%H,((1+a)*b)%H
        return (aa*X%H,(bb+aa)%H) if e%2 else (aa,bb)
    unit=int(H.resultant(pow_sum(n)[1]))
    assert unit==2 and pow(unit,(p-1)//2,p)==p-1
    print('independent rational Q3 witness',n,p,'unit',unit,flush=True)



def relaxed_upper_binomial():
    """Complete upper order-q² masks for the bounded p=1 (mod q) pool."""
    q,n,hi=3823,3823**2,180000000
    tested=rows=0
    for p in range(n+1,hi+1,q):
        if not isprime(p):
            continue
        # There is no p=1 mod q² in this specific range. For all other
        # entries the primitive q² roots form irreducible X^q-y,
        # with y ranging over nonidentity q-th roots.
        assert (p-1)%n, (p,'must check completely split upper conductor')
        tested+=1
        b=[1]*(q+1)
        for j in range(2,q+1):
            b[j]=-(p//j)*b[p%j]%p
        row=Poly([q+b[q]]+b[1:q],p)
        mask=Poly([1]*q,p).gcd(row)
        rows+=1
        for r in range(1,q):
            if mask.degree()<=0:
                break
            rows+=1
            row=Poly([pow(r+j*q,-1,p) for j in range(q)],p)
            mask=mask.gcd(row)
        assert mask.degree()==0, (p,mask)
    print('upper q^2 relative masks',tested,'rows',rows,'no stationary',flush=True)
    assert tested == 2376


def cross_reference(binary):
    from subprocess import check_output
    s,q,p=10323,31,213128659
    n=s*s
    def run(*a):
        return list(map(int,check_output([binary,*map(str,a)],text=True).split()))
    count,comp,*roots=run(n,p)
    assert [count,comp,*roots] == [2,181661030,4928521,14432421]
    assert run('--adjacent',n,p)==[count,comp,*roots]
    assert run('--depth-lift',n,p,*roots)==[124468428,43274723]
    case,detail=check_pair(s,q,p,field_data(q),carry=(comp,roots),binary=binary)
    assert case=='signed-cross-pair' and detail['d']==(35521443,106564329)
    assert detail['unit']==30483828 and not detail['square']
    print('PASS exact new fully split cross-conductor case:',detail,flush=True)


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--scan',type=int,nargs=3,metavar=('MAX_S','MAX_Q','MAX_M'))
    cli.add_argument('--case',type=int,nargs=3,metavar=('S','Q','P'))
    cli.add_argument('--min-s',type=int,default=3)
    cli.add_argument('--max-p',type=int,default=500000000)
    cli.add_argument('--fast')
    cli.add_argument('--fields',type=int)
    cli.add_argument('--relaxed-only',action='store_true')
    cli.add_argument('--pure-only',action='store_true')
    cli.add_argument('--cross-reference',metavar='CARRY_BINARY')
    cli.add_argument('--relaxed-seed',action='store_true')
    cli.add_argument('--relaxed-upper-binomial',action='store_true')
    args=cli.parse_args()
    if args.relaxed_upper_binomial:
        relaxed_upper_binomial()
    elif args.relaxed_seed:
        relaxed_seed3823()
    elif args.cross_reference:
        cross_reference(args.cross_reference)
    elif args.fields:
        for q0 in primerange(7,args.fields+1):
            q=int(q0)
            if q%6==1 and pow(2,(q-1)//3,q)==1 and pow(3,(q-1)//3,q)!=1:
                f=field_data(q)
                if f:
                    print(q, f[2], f[4], factorint(f[4]), flush=True)
                else:
                    print(q,'no certified probe',flush=True)
    elif args.scan:
        scan(*args.scan, min_s=args.min_s, fast=args.fast, max_p=args.max_p,
             relaxed_only=args.relaxed_only,pure_only=args.pure_only)
    elif args.case:
        s,q,p=args.case
        print(check_pair(s,q,p,field_data(q)),flush=True)
    else:
        kind,d=check_pair(327,109,213859,field_data(109))
        assert kind=='signed-pair' and d['unit']==174388 and not d['square']
        print('PASS #467 actual positive control',d)
