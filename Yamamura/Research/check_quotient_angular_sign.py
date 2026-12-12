"""Sign on an odd-order quotient, using only Smith factors and Jacobi.

Input matrix represents a unit multiplication or another automorphism
in the quotient's Smith basis. No rational prime factorization occurs
in smith_sign; brute permutation is used only on small test groups.
"""
from itertools import product
from math import gcd, prod
from random import Random

from sympy import Matrix, ZZ, jacobi_symbol
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp


def smith_sign(s, A):
    assert all(a>0 and a%2 for a in s)
    assert all(b%a==0 for a,b in zip(s,s[1:]))
    n=len(s)
    z=1
    last=1
    for j,m in enumerate(s):
        a=m//last
        last=m
        if a==1:
            continue
        B=[]
        for i in range(j,n):
            row=[]
            for k in range(j,n):
                u,r=divmod(A[i][k]*s[k],s[i])
                assert not r
                row.append(u%a)
            B.append(row)
        d=int(Matrix(B).det())
        j0=int(jacobi_symbol(d,a))
        assert j0
        z*=j0
    return z


def brute_sign(s,A):
    elems=list(product(*map(range,s)))
    idx={v:i for i,v in enumerate(elems)}
    pi=[]
    for x in elems:
        y=tuple(sum(a*b for a,b in zip(R,x))%s[i] for i,R in enumerate(A))
        pi.append(idx[y])
    assert len(set(pi))==len(pi)
    unseen=set(range(len(pi)))
    z=1
    while unseen:
        a=b=next(iter(unseen))
        length=0
        while b in unseen:
            unseen.remove(b)
            b=pi[b]
            length+=1
        assert b==a
        z*=(-1)**(length-1)
    return z


def smith_basis(lattice,M):
    D,S,T=(x.to_Matrix() for x in smith_normal_decomp(
                DomainMatrix.from_Matrix(lattice).convert_to(ZZ)))
    assert S*lattice*T==D
    s=[abs(int(D[j,j])) for j in range(D.rows)]
    A=(S*M*S.inv())
    assert all(a.is_Integer for a in A)
    return s,[[int(a) for a in row] for row in A.tolist()]


def quotient_ring_controls():
    # Work in Z[w]/(w^2-w-h), including different residue degrees and
    # prime powers inside these small odd-order principal ideal quotients.
    ct=0
    for h in (1,2,3,4,7):
        for a in range(1,11):
            for b in range(1,7):
                I=Matrix([[a,h*b],[b,a+b]])
                if not (1<abs(int(I.det()))<650 and I.det()%2):
                    continue
                for u,v in ((1,1),(2,3),(5,2)):
                    M=Matrix([[u,h*v],[v,u+v]])
                    if gcd(int(M.det()),int(I.det()))!=1:
                        continue
                    assert all(x.is_Integer for x in I.inv()*M*I)
                    s,A=smith_basis(I,M)
                    assert smith_sign(s,A)==brute_sign(s,A)
                    ct+=1
    print("full odd quotient ring permutations",ct,flush=True)


def synthetic_module_controls():
    rng=Random(797)
    ct=0
    for s in ([3,3,9],[3,9,9],[1,5,15],[3,15,45],[5,25],[1,7,49]):
        n=len(s)
        for _ in range(12):
            A=Matrix.eye(n)
            for i in range(n):
                units=[u for u in range(1,s[i]+1) if gcd(u,s[i])==1]
                A[i,i]=rng.choice(units)
            for _ in range(12):
                i,j=rng.sample(range(n),2)
                B=Matrix.eye(n)
                B[i,j]=rng.randrange(7)*s[i]//gcd(s[i],s[j])
                A=B*A
            A=[[int(x)%s[i] for x in row] for i,row in enumerate(A.tolist())]
            assert smith_sign(s,A)==brute_sign(s,A)
            ct+=1
    # The actual degree 1315485² indices from the independent real-angle
    # checker: p=811, roots 558 and 618, normalized odd contacts.
    p=811
    assert smith_sign([p,p],[[1-558,0],[0,1-618]])==-1
    # Single actual split through-degree angular contact at n=441,d=21.
    assert smith_sign([43],[[-12]])==1
    print("odd module cycles and actual-character blocks",ct,flush=True)

def lattice_solution(A, v):
    D,S,T=(x.to_Matrix() for x in smith_normal_decomp(
                DomainMatrix.from_Matrix(A).convert_to(ZZ)))
    assert S*A*T==D
    b=S*v
    y=[0]*A.cols
    for i in range(A.rows):
        q,r=divmod(int(b[i]),int(D[i,i]))
        assert r==0
        y[i]=q
    x=T*Matrix(y)
    assert A*x==v
    return x


def normalization_controls():
    # In a real quadratic order, test the congruence even while the common
    # ideal shares every rational support prime with the quotient ideal.
    ct=0
    for p in (3,5,7,11,13,17):
        for m in range(1,6):
            for k in range(1,5):
                h=1
                w=Matrix([[1,h],[1,2]])
                g2=p**(2*m)*w*w
                j=p**(2*m+k)*Matrix.eye(2)
                a=Matrix([p**(2*m)*2,p**(2*m)])
                v=lattice_solution(g2.row_join(j),a)
                c=Matrix(v[:2])
                want=w.inv()*w.inv()*Matrix([2,1])
                assert all((int(x)-int(y))%p**k==0 for x,y in zip(c,want))
                ct+=1
    print("exact localized-generator lattice congruences",ct,flush=True)


def actual_masked_25():
    from flint import fmpz_mat, fmpz_poly, nmod_poly
    from math import lcm
    from check_real_angular_reciprocity import (basis,coeff_mod,coordinates,
        fold,leg,ramified_real_data,real_index,val)
    n,d=25,5
    L=lcm(*range(1,n+1))
    A=[L]+[L//j for j in range(1,n+1)]
    F,C=basis(d)
    a=fmpz_poly(fold(A,d))%F
    t=fmpz_poly([0,1])
    rows=[]
    for i in range(F.degree()):
        rows.append([-a[j] for j in range(F.degree())])
        a=a*t%F
    P=fmpz_mat(rows).charpoly()
    W,J=int(P[0]),int(P[1])
    F25,_=basis(25)
    assert gcd(W,int(F25.resultant(fmpz_poly(A)%F25)))==1
    assert gcd(W,J)==31 and val(W,31)[0]==2
    assert real_index(n,d)==1
    U,V=coordinates(fold(A,d),C)
    S=U+V
    D=(U*U+t*U*V+V*V)%C
    assert coeff_mod(D,31)==0
    assert C.resultant(fmpz_poly([int(b)//31 for b in D.coeffs()]))%31
    # Both prime ideals at 31 appear at depth one; the exact saturated
    # collision ideal is 31 times the whole real order.
    u=coeff_mod((S*V)%C,31)
    assert u==fmpz_poly([7,25])
    Q=(u,u*t%C)
    M=[[int(Q[j][i]) for j in range(2)] for i in range(2)]
    bad=smith_sign([31,31],M)
    assert ramified_real_data(n,d)==(0,0,1,1)
    total=-1
    assert bad==total and total*bad==1
    # A different noncollision prime has positive angle and odd valuation;
    # angular silence is not rational squareness.
    assert val(W,11)[0]%2 and leg(1-9,11)==1
    print("actual n=25,d=5: total/bad/outside angle",total,bad,total*bad,
          "and private odd p=11",flush=True)
    # Recover the contact root directly in the two-dimensional real
    # quotient, not by factoring the original cyclotomic polynomial.
    F31=nmod_poly(list(map(int,C.coeffs())),31)
    u31=nmod_poly(list(map(int,U.coeffs())),31)%F31
    v31=nmod_poly(list(map(int,V.coeffs())),31)%F31
    G,Y,Z=v31.xgcd(F31)
    assert G==1
    root=(-u31*Y)%F31
    assert (root**5)%F31==1 and (root-1).gcd(F31)==1
    t31=nmod_poly([0,1],31)
    signs=[]
    for a in range(1,5):
        b=(1-root**a)%F31
        Q=(b,b*t31%F31)
        M=[[int(Q[j][i]) for j in range(2)] for i in range(2)]
        signs.append(smith_sign([31,31],M))
        assert ramified_real_data(n,d,twist=a)[-1]==1
    assert signs==[-1,1,1,-1]
    print("actual n=25,d=5: adaptive exponents bad signs",signs,
          "a=2 has negative outside product",flush=True)


if __name__=="__main__":
    quotient_ring_controls()
    synthetic_module_controls()
    normalization_controls()
    actual_masked_25()
