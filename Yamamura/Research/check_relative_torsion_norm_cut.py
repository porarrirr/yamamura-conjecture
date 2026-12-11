"""Relative norm support replay; finite cutoff extends #605."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, lcm, prod
from flint import fmpz, fmpz_mat, fmpz_mod_poly_ctx
from sympy import Poly, cyclotomic_poly, factorint, symbols

x = symbols("x")

def compounds(b):
 k=b-1
 c=[Q(1)]+[Q(b,b-j) for j in range(1,k+1)]
 maxdeg=max(comb(k,f)*f for f in range(1,k+1))
 ps=[Q(k)]
 for j in range(1,maxdeg+1):
  v=sum(c[i]*ps[j-i] for i in range(1,min(k,j-1)+1))
  if j<=k: v+=j*c[j]
  ps.append(-v)
 def es(a,f):
  e=[Q(1)]
  for j in range(1,f+1):
   e.append(sum((-1)**(i-1)*e[j-i]*ps[a*i] for i in range(1,j+1))/j)
  return e[-1]
 out={}
 for f in range(1,k+1):
  l=comb(k,f)
  p=[Q(0)]+[es(j,f) for j in range(1,l+1)]
  cs=[Q(1)]
  for j in range(1,l+1):
   cs.append(-sum(cs[i]*p[j-i] for i in range(j))/j)
  out[f]=sum(cs)
 return out



def scaled_exterior(b,k):
    d=b-1
    D=lcm(*range(1,b+1))
    C=[[0]*d for _ in range(d)]
    for j in range(d-1):
        C[j+1][j]=1
    for i in range(d):
        C[i][-1]=-(D**(d-i)*b//(i+1))
    idx=list(combinations(range(d),k))
    A=[]
    for ii,I in enumerate(idx):
        A.append([(D**k if ii==jj else 0)-
                  int(fmpz_mat([[C[i][j] for j in J] for i in I]).det())
                  for jj,J in enumerate(idx)])
    return Q(int(fmpz_mat(A).det()),D**(k*len(idx)))


def reciprocal_square(b):
    D=lcm(*range(1,b+1))
    d=b-1
    c=[D//i for i in range(1,b+1)]
    H,J=Poly(c[::-1],x),Poly(c,x)
    F=Q(int(H.resultant(J)),int(H.eval(1)*(-1)**d*H.eval(-1)*c[-1]**(2*d-2)))
    a,c=isqrt(F.numerator),isqrt(F.denominator)
    assert F==Q(a,c)**2 and a
    return Q(a,c)


SEED_FACTORS={
 7088403629398759990615633001264027:(8332470659412503,850696500370100509),
}


def checked_factors(z):
    z=int(z)
    F={int(p):int(a) for p,a in factorint(z,limit=400000).items()}
    for c in list(F):
        if c in SEED_FACTORS:
            multiplicity=F.pop(c)
            assert prod(SEED_FACTORS[c])==c
            for p in SEED_FACTORS[c]:
                F[p]=F.get(p,0)+multiplicity
    assert prod(p**a for p,a in F.items())==z
    assert all(fmpz(p).is_prime() for p in F),(z,F)
    return F


def certified_polynomial(p,b):
    R=fmpz_mod_poly_ctx(p)
    X=R([0,1])
    H=R([b*pow(i,-1,p)%p for i in range(1,b+1)])
    unit, ff=H.factor()
    product=R([unit])
    for F,m in ff:
        product*=F**m
        f=F.degree()
        assert X.pow_mod(p**f,F)==X%F
        for ell in checked_factors(f):
            assert F.gcd(X.pow_mod(p**(f//ell),F)-X).degree()==0
    assert H==product
    return X,ff


def tests(b,ell,value,only_even,hits,checked):
    assert value
    for p in checked_factors(abs(value.numerator)):
        if p<=b:
            continue
        checked["rational candidate"]+=1
        X,ff=certified_polynomial(p,b)
        for F,m in ff:
            f=F.degree()
            if f<3 or min(checked_factors(f))!=ell or (only_even and f%2):
                continue
            checked["residue candidate"]+=1
            # Any q-power order with q>p and Frobenius degree f divides Phi_f(p).
            E=int(Poly(cyclotomic_poly(f,x),x).eval(p))
            if not X.pow_mod(E,F).is_one():
                continue
            assert X.pow_mod((p**f-1)//(p**(f//ell)-1),F).is_one()
            candidates=sorted(q for q in checked_factors(E) if q>p)
            hits.append((b,p,f,tuple(candidates)))
            assert all(not X.pow_mod(q*q,F).is_one() for q in candidates)


def main():
    hits=[]
    checked=Counter()
    for b in (8,9):
        C=compounds(b)
        for k in sorted({min(checked_factors(f)) for f in range(3,b)}):
            assert C[k]==scaled_exterior(b,k)
            if k==2:
                assert C[k]**2==reciprocal_square(b)**2
            tests(b,k,C[k],False,hits,checked)
    for b in range(10,15):
        Q2=reciprocal_square(b)
        # Finite reciprocal support is factored, with each factor proven prime.
        tests(b,2,Q2,True,hits,checked)
    assert hits==[(8,1666211,3,()),(9,29,3,(67,)),(9,356749,5,(20783531,4780676851))]
    print("eligible cyclotomic packets and tested large prime orders",hits)
    print("no order q or q^2 in Bands 8–9, or even orbit in Bands 10–14",checked)


if __name__=="__main__":
    main()
