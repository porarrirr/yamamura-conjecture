#!/usr/bin/env python3
"""Exact half-degree collision pencil and reciprocal-contact certificates."""
from math import lcm, gcd, comb
from flint import fmpz_poly, fmpq_poly, fmpz_mat
from time import perf_counter
X=fmpz_poly([0,1])
def cyclo(q,d):
 return fmpz_poly([int(j%(d//q)==0) for j in range(d-d//q+1)])
def real(q,d):
 phi=cyclo(q,d)
 D=phi.degree()//2
 P=fmpz_poly([int(phi[D])])
 pp,p=2+0*X,X
 for j in range(1,D+1):
  if phi[D+j]:P+=p*phi[D+j]
  pp,p=p,X*p-pp
 assert P.degree()==D
 return P,phi
def pair(A,P,phi):
 E=O=0*X
 ar=A%phi
 for c in reversed(ar.coeffs()):
  E,O=(fmpz_poly([c])-O)%P,(E+X*O)%P
 return E,O
def ramanujan(q,d,k):
    if k%d==0:
        return d-d//q
    return -d//q if k%(d//q)==0 else 0


def half_trace(q,d,z):
    out=0
    for j,c in enumerate(z.coeffs()):
        s=sum(comb(j,i)*ramanujan(q,d,j-2*i) for i in range(j+1))
        assert s%2==0
        out+=s//2*c
    return out


def compare_pencil(q,d,A,P,phi,E,O):
    N=(E*E+X*E*O+O*O)%P
    B=(2*E+X*O)%P
    W=P.resultant(N)
    one,inv,_=fmpq_poly(N).xgcd(fmpq_poly(P))
    assert one==1
    J=W*half_trace(q,d,(fmpq_poly(B)*inv)%fmpq_poly(P))
    columns=[]
    a=(-A)%phi
    for _ in range(phi.degree()):
        columns.append([a[i] for i in range(phi.degree())])
        a=a*X%phi
    D=fmpz_mat(list(map(list,zip(*columns)))).charpoly()
    assert (W,J)==(D[0],D[1])
    for t in (-17,0,1,31):
        assert P.resultant((fmpz_poly([t*t])+t*B+N)%P)==D(t)


def run(q,d,exact=True):
    n=q*q
    L=lcm(*range(1,n+1))
    A=fmpz_poly([L]+[L//j for j in range(1,n+1)])
    P,phi=real(q,d)
    E,O=pair(A,P,phi)
    # Check Horner decomposition in the original cyclotomic ring when small.
    if q<10:
        zinv=X**(d-1)%phi
        zsum=(X+zinv)%phi
        def mod_eval(f):
            v=fmpz_poly()
            for c in reversed(f.coeffs()):
                v=(v*zsum+c)%phi
            return v
        assert (mod_eval(E)+X*mod_eval(O)-A)%phi==0
        compare_pencil(q,d,A,P,phi,E,O)
    if exact:
        start=perf_counter()
        re,ro=P.resultant(E),P.resultant(O)
        g=gcd(re,ro)
        assert g==1
        print(q,d,P.degree(),re.bit_length(),ro.bit_length(),g,
              f"{perf_counter()-start:.3f}s",flush=True)


def correlation_control():
    # Finite test of the generic even-order, odd-index parity identity.
    # m=2,4,6,8,10 checks include involutory r and a proper odd-index subgroup.
    hits=0
    for m in (2,4,6,8,10):
        for r in range(1,m):
            if gcd(r,m)%2==0:
                continue
            for u in range(1<<m):
                bit=lambda j: (u>>(j%m))&1
                for delta in (0,1):
                    if bit(0)^bit(r)^delta!=1:
                        continue
                    if any(bit(j)^bit(-j)^bit(r+j)^bit(r-j)^
                           (delta*(int(j==r)^int(j==(-r)%m))) for j in range(m)):
                        continue
                    assert (u.bit_count()%2)==((m//2)%2)^delta
                    hits+=1
    assert hits
    print("verified local parity identities",hits,flush=True)


if __name__=="__main__":
    import sys
    if sys.argv[1:]:
        for q in map(int,sys.argv[1:]):
            for d in (q,q*q):
                run(q,d)
    else:
        for q,d in ((5,5),(5,25),(7,7),(7,49),(29,29),(29,841),(41,41)):
            run(q,d)
        correlation_control()
