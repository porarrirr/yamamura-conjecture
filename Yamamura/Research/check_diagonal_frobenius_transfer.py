"""Exact rational norms, finite-field transfers and actual neighbor obstructions."""

from fractions import Fraction
from math import gcd, isqrt, lcm
from warnings import filterwarnings

import sympy as S
from sympy.utilities.exceptions import SymPyDeprecationWarning

filterwarnings("ignore", category=SymPyDeprecationWarning)
X = S.Symbol("x")
Q = S.Rational


def band(n, p):
    e, P = 0, 1
    while P * p <= n:
        P *= p
        e += 1
    return e, n // P


def hard(n):
    t = 1 << (n.bit_length() - 1)
    return 6*t <= 4*n < 7*t


def harmonic(m, p=None):
    """Monic m*(1+X/2+...+X^(m-1)/m)."""
    if p is None:
        return S.Poly.from_list([Q(m, k) for k in range(m, 0, -1)], X, domain=S.QQ)
    return S.Poly.from_list([m*pow(k, -1, p) % p for k in range(m, 0, -1)], X, modulus=p)


def geom(x, h, n):
    """Independent binary geometric sum; uses no inverse of x-1."""
    one = h.one
    z, g = one, h.zero
    a, w = x.rem(h), one.rem(h)
    while n:
        if n & 1:
            g = (g + z*w).rem(h)
            z = (z*a).rem(h)
        w = (w*(one+a)).rem(h)
        a = (a*a).rem(h)
        n >>= 1
    return z, g


def ppow(x, h, n):
    if n < 0:
        x, n = S.invert(x, h), -n
    r = h.one
    while n:
        if n & 1:
            r = (r*x).rem(h)
        x = (x*x).rem(h)
        n >>= 1
    return r.rem(h)


def frobenius_value(h, p, numerator, denominator=1):
    """Kummer-free arithmetic check using a formal beta with beta^(b^2) = alpha.

    Return alpha^n predicted by the polynomial exponent transfer. The
    signed exponent sum is computed modulo b^2*(p^d-1) on each irreducible
    residue orbit; no gigantic f(p) has to be used by this path.
    """
    m = h.degree()+1
    c = [sum(numerator[i]*numerator[j-i]
             for i in range(max(0,j-len(numerator)+1),min(j,len(numerator)-1)+1))
         for j in range(2*len(numerator)-1)]
    assert m < p and sum(a*p**j for j, a in enumerate(numerator)) % denominator == 0
    rows = []
    for f, mult in S.factor_list(h)[1]:
        assert mult == 1
        d = f.degree()
        modulus = p**d - 1
        b2 = denominator**2
        exponent = sum(a*pow(p,j,b2*modulus) for j,a in enumerate(c)) % (b2*modulus)
        assert exponent % b2 == 0
        alpha = S.Poly(X, X, modulus=p).rem(f)
        # Raising to Frobenius iterates in Fp[X]/f is checked separately at b=1.
        if denominator == 1:
            u = f.one
            for j,a in enumerate(c):
                u = (u*ppow(ppow(alpha,f,pow(p,j,modulus)), f, a)).rem(f)
            assert u == ppow(alpha,f,exponent)
        rows.append((f, ppow(alpha,f,exponent//b2)))
    return rows


def exact_constants():
    h3, h4 = [harmonic(m).as_expr() for m in (3,4)]

    def norm(h,a,b=1):
        return S.resultant(h,a,X)/S.resultant(h,b,X)

    Dminus = norm(h3,X**9-81,81*(X-1))
    Dident = norm(h4,S.cancel((X**9-1)/(X-1)))
    Dcycle = norm(h4,256-X**3,X**3*(X-1))
    ab, aplusb, L = -4/X, -Q(4,3)-X, 256/X**4
    f = S.cancel(S.cancel((X**9-1)/(X-1))*(L**2*ab-L*aplusb+1)/(ab-aplusb+1))
    num,den = S.fraction(f)
    trans = S.rem(num*S.invert(den,h4,X),h4,X)
    Ntrans = norm(h4,trans)
    assert S.discriminant(h3,X) == -Q(39,4)
    assert S.discriminant(h4,X) == -Q(8176,27)
    assert S.Poly(h4,X,domain=S.QQ).is_irreducible
    assert Dminus == Q(61,256)
    assert Dident == Q(203832571,6561)
    assert Dcycle == Q(1451327,45)
    assert trans == Q(802624,18225)*X**2-Q(934864,6075)*X+Q(190798681,6075)
    assert Ntrans == Q(278775892608825295892209,8968066875)
    # Positivity rules out the negative discriminant squareclass, and each
    # displayed prime proves the remaining class is nontrivial.
    for value,q in ((Dminus,61),(Dident,103),(Dcycle,31),(Ntrans,509)):
        assert value > 0 and S.isprime(q) and value.p % q == 0
        assert value.p % (q*q) != 0 and value.q % q != 0
    return h3,h4,Dminus,Dident,Dcycle,trans


def diagonal_value(h, p, sign, height, constants):
    _,_,dminus,did,dcyc,trans = constants
    facs = S.factor_list(h)[1]
    typ = tuple(sorted(f.degree() for f,_ in facs))
    if sign == -1:
        return typ, 1 if typ == (1,1) or height % 2 == 0 else rational_mod(dminus,p)
    if typ == (1,1,1) or height % lcm(*typ) == 0:
        return typ, rational_mod(did,p)
    if typ == (3,):
        return typ, rational_mod(dcyc,p)
    assert typ == (1,2)
    f = next(f for f,_ in facs if f.degree()==1)
    r = -(int(f.nth(0))) % p
    return typ, rational_mod(trans.subs(X,r),p)


def rational_mod(a,p):
    a = S.Rational(a)
    return int(a.p)*pow(int(a.q),-1,p) % p


def closed_tables():
    constants = exact_constants()
    h3,h4 = constants[:2]
    seen = {}
    hard_rows = {}
    excluded = 0
    x = S.Poly(X,X)
    for sign, m, hQ in ((-1,3,h3),(1,4,h4)):
        assert S.Poly(hQ,X).degree() == m-1
        for p in map(int,S.primerange(7,18000)):
            s = 2*p+sign
            n = s*s
            assert band(n,p) == (2,m)
            h = harmonic(m,p)
            if h.eval(1) % p == 0 or h.discriminant() % p == 0:
                excluded += 1
                continue
            x = S.Poly(X,X,modulus=p)
            actual = int(h.resultant(geom(x,h,n)[1])) % p
            typ, expected = diagonal_value(h,p,sign,1,constants)
            assert actual == expected, (p,sign,typ,actual,expected)
            char = int(S.legendre_symbol(actual,p))
            key = (sign,typ,char)
            seen[key] = seen.get(key,0) + 1
            if hard(n):
                hard_rows.setdefault(key,(s,p,n,actual))
    # Both signs really occur in every hard interval type except split band 3.
    for sign, types in ((-1,((1,1),(2,))), (1,((1,1,1),(1,2),(3,)))):
        for typ in types:
            chars = {key[2] for key in hard_rows if key[:2] == (sign,typ)}
            expect = {1} if sign == -1 and typ == (1,1) else {-1,1}
            assert expect <= chars
    return sum(seen.values()),excluded,hard_rows


def higher_periods():
    const=exact_constants()
    rows=0
    joint=[]
    for p in map(int,S.primerange(7,1100)):
        char={}
        for sign,m in ((-1,3),(1,4)):
            h=harmonic(m,p)
            if h.eval(1)%p == 0 or h.discriminant()%p == 0:
                continue
            x=S.Poly(X,X,modulus=p)
            # Test two complete power periods at small p; binomial and
            # exact resultant checks use the full squared integer degree.
            for L in (range(1,13) if p<240 else (1,2,3)):
                n=(2*p**L+sign)**2
                assert band(n,p)==(2*L,m)
                v=int(h.resultant(geom(x,h,n)[1]))%p
                typ,g=diagonal_value(h,p,sign,L,const)
                assert v==g
                rows+=1
            period=lcm(*(f.degree() for f,_ in S.factor_list(h)[1]))
            char[sign]=[int(S.legendre_symbol(diagonal_value(h,p,sign,j,const)[1],p))
                        for j in range(1,1+period)]
        if set(char)=={-1,1} and char[-1][0]==-1 and set(char[1])=={-1}:
            if hard((2*p-1)**2) and hard((2*p+1)**2):
                joint.append(p)
    assert joint
    return rows,joint[:8]


def diagonal_controls():
    count = 0
    for g,b in [([-1,2],1),([1,2],1),([1,-2,3],1),([-1,0,2],1),
                ([-2,3],1),([5,-4,0,3],1),([-1,0,3],2),([-3,3],2),
                ([2,5],3),([3,-2,10],3),([-1,3],2)]:
        for p in map(int,S.primerange(7,300)):
            u = sum(a*p**j for j,a in enumerate(g))
            if u % b or not u//b % 2:
                continue
            n=(u//b)**2
            d,m=band(n,p)
            if m < 2 or p <= m or d != 2*(len(g)-1):
                continue
            H = harmonic(m,p)
            x = S.Poly(X,X,modulus=p)
            if H.discriminant() % p == 0 or H.eval(1) % p == 0:
                continue
            yn = geom(x,H,n)[0]
            for f,z in frobenius_value(H,p,g,b):
                assert yn.rem(f)==z
                count+=1
    return count


def all_digit_silence():
    count = 0
    for m in range(2,31):
        # Choose a/b strictly between sqrt(m) and sqrt(m+1).
        b=6*m
        a=isqrt(m*b*b)+1
        c=gcd(a,b)
        a//=c
        b//=c
        assert m*b*b < a*a < (m+1)*b*b
        E=b*lcm(*range(1,m))
        p=2*b*((m+10)//(2*b)+1)+1
        done=0
        while done < 3:
            if S.isprime(p):
                H=harmonic(m,p)
                if H.eval(1)%p and rational_mod(1-Q(a,b),p) != 0:
                    # Ensure the m-th band from an exact rational lower bound,
                    # using p^E >= p^min(E,64); upper bound is (a/b)^2 < m+1.
                    assert (Fraction(a,b)-(Fraction(a,b)-1)/p**min(E,64))**2 > m
                    for d in range(1,m):
                        d0=p**d-1
                        z=(pow(p,E,b*d0)-1)%(b*d0)
                        assert z % b == 0 and (1+a*(z//b)) % d0 == 1 % d0
                        count += 1
                    done += 1
            p+=2*b
    # Actual n=(2p^2-1)^2 and n=(3p^2-1)^2/4 replayed in the band.
    for p in map(int,S.primerange(7,200)):
        for s,e,m in [(2*p*p-1,4,3),((3*p*p-1)//2,4,2)]:
            n = s*s
            assert band(n,p)==(e,m)
            H=harmonic(m,p)
            assert geom(S.Poly(X,X,modulus=p),H,n)[1] == H.one
    return count


def neighbor_counterexamples():
    out=[]
    for s,extra in [(5,751),(7,19),(21,281),(59,None)]:
        n=s*s
        assert hard(n)
        rows=[]
        for p in sorted(set(S.factorint(s-1)) | set(S.factorint(s+1))):
            p=int(p)
            if p==2:
                continue
            e,m=band(n,p)
            H=harmonic(m,p)
            x=S.Poly(X,X,modulus=p)
            a=1 if m==1 else int(H.resultant(geom(x,H,n)[1]))%p
            assert S.legendre_symbol(a,p)==1
            rows.append((p,e,m,a))
        out.append((s,rows))
        if s in (5,7):
            L=lcm(*range(1,n+1))
            A=S.Poly.from_list([L//k for k in range(n,0,-1)]+[L],X)
            G=S.Poly.from_list([1]*n,X)
            D=int(A.resultant(G))
            allp=list(S.factorint(s*(s*s-1)))
            for p in allp+[extra]:
                p=int(p); v=0; U=D
                while U%p==0:
                    U//=p;v+=1
                local=(v%2==0 and (U%8==1 if p==2 else S.legendre_symbol(U,p)==1))
                assert local == (p in allp)
    return out


def cutoff_controls():
    # Complete, elementary order certificates for the two very large
    # selected primes. Small leaves are proved prime by trial division.
    nodes={
       41238000372929989: (2,{2:2,3:1,347:1,2298161:1,4309297:1}),
       155067615094448532169939080715639: (3,{2:1,3:1,11:2,1153609:1,
                                           4489813:1,41238000372929989:1}),
       2779530283277893: (None,{2:2,3:2,2311:1,115879:1,288313:1}),
    }

    def certified(p):
        if p not in nodes:
            assert p > 1 and p < 6000000
            assert all(p%i for i in range(2,isqrt(p)+1))
            return
        generator,factors=nodes[p]
        c=1
        for q,e in factors.items():
            certified(q)
            c*=q**e
        assert c==p-1
        def full(g):
            return pow(g,p-1,p)==1 and all(gcd(pow(g,(p-1)//q,p)-1,p)==1 for q in factors)
        if generator is None:
            generator=next(g for g in range(2,1000) if full(g))
        assert full(generator)

    rows=[(155067615094448532169939080715639,2,23,1),
          (2779530283277893,1,13,-1)]
    for p,L,B,sign in rows:
        certified(p)
        n=(2*p**L-1)**2
        assert hard(n) and band(n,p)==(2*L,3)
        for q in map(int,S.primerange(3,B+1)):
            assert band(n,q)[1]==1
        H=harmonic(3,p)
        actual=int(H.resultant(geom(S.Poly(X,X,modulus=p),H,n)[1]))%p
        assert (1 if sign==1 else p-1)==pow(actual,(p-1)//2,p)
    return rows


def main():
    print("closed diagonal rows, exceptional primes, hard controls:",closed_tables())
    print("higher-height checks and hard joint controls:",higher_periods())
    print("general signed Frobenius comparison rows:",diagonal_controls())
    print("fixed-digit congruence rows:",all_digit_silence())
    print("actual two-neighbor obstructions:",neighbor_counterexamples())
    print("certified small-prime block and moving-prime controls:",cutoff_controls())


if __name__=="__main__":
    main()
