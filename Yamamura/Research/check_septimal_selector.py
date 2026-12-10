"""Exact septimal leading signs and the complete reciprocal tree."""
from fractions import Fraction
from math import isqrt
import sympy as S

Q = 7
X = S.symbols("x")
BAND5 = [25,129,169,289,409,481,489,625,729,769,825,841,1009,1081,1161,
         1201,1209,1225,1249,1441,1521,1561,1609,1641,1681,1689,1801,1825,
         1849,1969,2001,2025,2041,2049,2089,2121,2161,2361]
TREE = [6,42,48,295,299,337,341,2096,2390,14675,16731,16735,102728]


def depth(n):
    e = 0
    while Q**(e+1) <= n:
        e += 1
    return e


def harmonic_tree():
    # For each candidate depth, one exact prefix pass suffices.
    front = [0]
    actual = []
    count = 0
    while front:
        cand = [n for a in front for n in range(max(1,Q*a),Q*a+Q)]
        e = depth(max(cand))
        assert all(depth(n) == e for n in cand)
        mod = Q**(e+1)
        targets = set(cand)
        count += len(targets)
        front = []
        v = 0
        for n in range(1,max(cand)+1):
            u = n
            d = 1
            while u%Q == 0:
                u //= Q
                d *= Q
            v = (v+(Q**e//d)*pow(u,-1,mod))%mod
            if n in targets and v == 0:
                front.append(n)
        actual.extend(front)
    assert actual == TREE
    assert all(isqrt(n)**2 != n for n in actual if n%2)
    print(f"{count} children exhaust the harmonic parent tree")


def mul(a,b,f):
    """Small direct polynomial quotient, coefficients ascending."""
    d=len(f)
    c=[0]*(2*d-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):
            c[i+j]+=v*w
    for i in range(len(c)-1,d-1,-1):
        for j,w in enumerate(f):
            c[i-d+j]-=c[i]*w
    return tuple(v%Q for v in c[:d])


def pw(a,n,f):
    y=(1,)+(0,)*(len(f)-1)
    while n:
        if n&1:
            y=mul(y,a,f)
        a=mul(a,a,f)
        n//=2
    return y


def independent_quadratic_table(f,T):
    d=len(f)
    one=(1,)+(0,)*(d-1)
    x=(0,1)+(0,)*(d-2)
    minus_one=(6,)+(0,)*(d-1)
    inv_diff=pw((6,1)+(0,)*(d-2),T-1,f)
    assert mul(inv_diff,(6,1)+(0,)*(d-2),f)==one
    assert pw(x,T//2,f)==minus_one and pw(x,T,f)==one
    for r in S.factorint(T):
        assert pw(x,T//r,f)!=one
    out={}
    for m in sorted({s*s%T for s in range(1,T,2)}):
        P=list(pw(x,m,f));P[0]=(P[0]-1)%Q
        g=mul(P,inv_diff,f)
        z=pw(g,T//2,f)
        assert z in (one,minus_one)
        out[m]=z==minus_one
    return out


def band_check():
    periods=[6,6,48,6,2400,6]
    calc={}
    for b,T in enumerate(periods,1):
        f=S.Poly(sum(pow(i,-1,Q)*X**(i-1) for i in range(1,b+1)),X,modulus=Q).monic()
        if b==6:
            f=f.exquo(S.Poly(X-1,X,modulus=Q))
        one=S.Poly(1,X,modulus=Q)
        if f.degree()<=0:
            calc[b]=[]
            continue
        P=one
        G=S.Poly(0,X,modulus=Q)
        wanted={s*s%T for s in range(1,T,2)}
        ans={}
        for m in range(T):
            if m in wanted:
                unit=int(S.resultant(f,G))%Q
                assert unit
                ans[m]=pow(unit,3,Q)==6
            G=(G+P).rem(f)
            P=(P*S.Poly(X,X,modulus=Q)).rem(f)
        calc[b]=[m for m in sorted(ans) if ans[m]]
        if b in (3,5):
            f0=tuple(int(f.nth(i))%Q for i in range(f.degree()))
            assert independent_quadratic_table(f0,T)==ans
    assert calc == {1:[],2:[3],3:[25,33],4:[3],5:BAND5,6:[]}
    nonres=sum(s*s%2400 in BAND5 for s in range(1,1200,2))
    assert Fraction(nonres,600)==Fraction(77,150)
    print("all six band tables; 92 degree-two/four finite-field checks")
    print("band 5: 38 of 88 square residue types, 308 of 600 odd root classes")


if __name__=="__main__":
    harmonic_tree()
    band_check()


def full_controls():
    from math import lcm
    from sympy import divisors, cyclotomic_poly
    for N, expected in [(25,6),(49,1),(81,1),(121,1),(225,6)]:
        D=lcm(*range(1,N+1))
        R=1
        for d in divisors(N)[1:]:
            row=[0]*d
            row[0]=D
            for j in range(1,N+1):
                row[j%d]+=D//j
            R*=int(S.resultant(S.Poly(cyclotomic_poly(d,X),X),
                               S.Poly.from_list(row[::-1],X)))
        v=0
        while R%7==0:
            v+=1
            R//=7
        assert v%2==0 and pow(R%7,3,7)==expected
    for N, expected in [(6561,6),(12321,1),(12769,6),(14161,6)]:
        e=depth(N)
        b=N//7**e
        f=S.Poly(sum(pow(i,-1,7)*X**i for i in range(1,b+1)),X,modulus=7)
        G=S.Poly(0,X,modulus=7)
        Y=S.Poly(X,X,modulus=7)
        for _ in range(N):
            G=(Y*G+1).rem(f)
        unit=int(S.resultant(f,G))%7
        unit=unit*pow(int(f.LC())%7,N-1-G.degree(),7)%7
        assert pow(unit,3,7)==expected
    print("five exact full norm products and four direct full-degree F_7 resultants")


if __name__=="__main__":
    full_controls()
