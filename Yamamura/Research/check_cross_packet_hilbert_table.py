"""Complete strict-Q3 degree-25 symbol table; optional actual tower replay."""
from argparse import ArgumentParser
from hashlib import sha256
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

from flint import fmpz, fmpz_poly
from sympy import isprime
from sympy.ntheory.modular import crt

LEDGER_SHA = "15f5f06502a49176e5dbcfabfebb6efd036d3d018affbee58c55118d6f617f83"


def leg(u, p):
    t = pow(u % p, (p-1)//2, p)
    assert t in (1, p-1)
    return int(t != 1)


def depth_unit(a, p):
    assert a != 0
    e = 0
    while a % p == 0:
        a //= p
        e += 1
    return e, a % p


def symbol(a, x, p):
    e, u = depth_unit(a, p)
    f, v = depth_unit(x, p)
    return ((p//2)*e*f + leg(u,p)*f + leg(v,p)*e) % 2


def exact_small():
    n = 25
    L = lcm(*range(1,n+1))
    F = fmpz_poly([L]+[L//j for j in range(1,n+1)])
    def norm(d):
        G = fmpz_poly([int(j%(d//5)==0) for j in range(d-d//5+1)])
        return int(G.resultant(F % G))
    A,B = norm(5), norm(25)
    U,r = divmod(A*B,11)
    assert not r and gcd(U,2*3*7*11*73) == 1 and A>0 and B>0
    assert depth_unit(A,11)[0] == 1 and depth_unit(B,11)[0] == 0
    assert leg(A,3) == leg(B,3) == 1 and leg(B,11) == 0
    for companion in (7,73):
        assert isprime(companion)
        assert leg(A,companion) == 0 and leg(B,companion) == 1
        m = 3*companion
        start,step = map(int,crt([8,11,U], [pow(m,-1,8),
                                          -pow(m,-1,11)%11, pow(m,-1,U)]))
        # At 11 use the nonsquare -1 as divided unit. At every prime
        # of the potentially unfactored U the multiplier is a square.
        for k in range(10000):
            l = start+k*step
            if fmpz(l).is_probable_prime():
                assert fmpz(l).is_prime()  # FLINT proven primality
                break
        else:
            raise AssertionError("no CRT auxiliary prime within scan")
        x = m*l
        assert x % 8 == 1 and x % U == 1
        assert gcd(l,m*11*U) == 1
        rows = {p:(symbol(A,x,p), symbol(B,x,p), symbol(A*B,x,p))
                for p in (3,11,companion,l)}
        assert rows == {3:(1,1,0), 11:(1,0,1), companion:(0,1,1), l:(0,0,0)}
        # At 2 the multiplier is square, at infinity it is positive,
        # and away from 2,3,11,companion,l and div(U) all inputs are units.
        print("n=25", "companion",companion, "CRT progression index",k,
              "auxiliary digits",len(str(l)), "negative supports",
              (3,11),(3,companion),(11,companion),flush=True)


def tower(path):
    pth = Path(path)
    assert sha256(pth.read_bytes()).hexdigest() == LEDGER_SHA
    h = 10515
    api = run_path(str(pth))
    n = 3**(2*h)
    assert api["strict_q3"](n)
    for p,want in [(19,(2,7,1,9)),(109,(2,21,1,37))]:
        assert isprime(p)
        D,U,_,rows,*_ = api["local_tower"](3,h,p)
        half = [api["sector"](3,h,p,2,i) for i in (0,1)]
        v = sum(r for r,_ in half)
        w = half[0][1]*half[1][1] % p
        assert (D,U,v,w) == want and leg(U,p) == 0
        assert v == D-v == 1
        assert {(order,f,depth) for order,_,_,f,depth,_,_ in rows} == (
            {(3,1,1),(9,1,1)} if p==19 else {(9,1,1),(27,1,1)})
        x = next(x for x in range(1,p) if leg(x,p))
        y = U*pow(w,-1,p) % p
        assert (symbol(p*w,x,p), symbol(p*y,x,p), symbol(p*p*U,x,p)) == (1,1,0)
        print("n=3^21030",p,"shared odd; full square", (D,U,v,w), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--ledger", help="immutable helper from #812")
    args = parser.parse_args()
    exact_small()
    if args.ledger:
        tower(args.ledger)
