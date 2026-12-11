"""Full odd collision screens via exact rational inversion conductor by conductor."""
from math import gcd, lcm
from time import monotonic

from flint import fmpq_poly, fmpz_poly, nmod_poly
from sympy import Poly, cyclotomic_poly, divisors, factorint, symbols


X = symbols("X")


def cyclotomic(d):
    return fmpz_poly([int(c) for c in reversed(Poly(cyclotomic_poly(d,X),X).all_coeffs())])


def blocks(n):
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    data=[]
    overlaps=[]
    for d in divisors(n)[1:]:
        phi=cyclotomic(int(d))
        a=A%phi
        v=abs(int(phi.resultant(a)))
        assert v and v%2==1
        q,b,_=fmpq_poly(a).xgcd(fmpq_poly(phi))
        assert q==1 and b*fmpq_poly(a)%fmpq_poly(phi)==1
        E=int(b.denom())
        assert v%E==0
        c=v//E
        for e,u,_ in data:
            g=gcd(u,v)
            if g!=1:
                overlaps.append((e,int(d),g))
        data.append((int(d),v,c))
    # Compute the two actual degree-prime coranks, regardless of tame CRT.
    wild=[]
    for p in factorint(n):
        g=nmod_poly([1]*n,int(p))
        a=nmod_poly([int(k)%p for k in A],int(p))
        x=nmod_poly([0,1],int(p))
        wild.append((int(p),g.gcd(a).degree(),g.gcd((1-x)*a).degree()))
    return [(d,v.bit_length(),c) for d,v,c in data],overlaps,wild


def main():
    st=monotonic()
    for n in [25,49,441]:
        out,overlaps,wild=blocks(n)
        print(n,out,overlaps,wild,flush=True)
        assert all(v==0 and u==1 for _,v,u in wild)
        if n==25:
            assert out[0][2]==31 and out[1][2]==1 and not overlaps
        if n in (49,441):
            assert all(c==1 for _,_,c in out) and not overlaps
    print(f"exact complete odd collision screens PASS, {monotonic()-st:.2f}s")


if __name__=="__main__":
    main()
