"""Exact ideal-index check for the inverse primitive norm decomposition."""
from math import isqrt, lcm, prod
from flint import fmpz_mat, fmpz_poly
from sympy import Symbol, cyclotomic_poly
from check_parent_newton_hasse import harmonic, replay


def input_pair(q,d,shift,degree=None):
    if degree is None:
        assert d in (q,q*q)
        step=d//q
        F=fmpz_poly([int(j%step==0) for j in range(step*(q-1)+1)])
        aa=harmonic(q).copy()
    else:
        assert degree%d==0
        F=fmpz_poly(list(map(int,reversed(cyclotomic_poly(d,Symbol("X"),polys=True).all_coeffs()))))
        L=lcm(*range(1,degree+1))
        aa=[L]+[L//j for j in range(1,degree+1)]
    aa[0]+=shift
    return F,aa


def inverse_primitive(q,d,shift,degree=None):
    F,aa=input_pair(q,d,shift,degree)
    acc=[0]*d
    for j,a in enumerate(aa):
        acc[j%d]+=a
    X=fmpz_poly([0,1])
    A=fmpz_poly(acc)%F
    B=fmpz_poly([acc[-j%d] for j in range(d)])%F
    rows=[]
    for C in (A,B):
        for _ in range(F.degree()):
            rows.append([C[j] for j in range(F.degree())])
            C=(C*X)%F
    H=fmpz_mat(rows).hnf()
    g=abs(int(prod(H[j,j] for j in range(F.degree()))))
    w=int(F.resultant(A))
    assert w>0 and 0<g and w%g==0
    assert all(H[i,j]==0 for i in range(F.degree(),H.nrows())
               for j in range(F.degree()))
    return w,g


def real_ideal_index(q,d,shift,degree=None):
    F,A=input_pair(q,d,shift,degree)
    r=F.degree()//2
    Y=fmpz_poly([0,1])
    T0,T1=fmpz_poly([2]),Y
    C=fmpz_poly([F[r]])
    for k in range(1,r+1):
        C+=F[r+k]*T1
        T0,T1=T1,Y*T1-T0
    assert C.degree()==r and C[r]==1
    U,V=fmpz_poly(),fmpz_poly()
    for a in reversed(A):
        U,V=a-V,(U+Y*V)%C
    # Validate the real/complex pair before using its lattice.
    invX=fmpz_poly([0]*(d-1)+[1])%F
    X=fmpz_poly([0,1])
    t=(X+invX)%F
    def evaluate(P):
        B=fmpz_poly()
        for c in reversed(P.coeffs()):
            B=(B*t+c)%F
        return B
    assert (evaluate(U)+X*evaluate(V))%F==fmpz_poly(A)%F
    assert evaluate(C)==0
    # Unit resultant gcd is a cheap sufficient certificate; the HNF is exact
    # even when the two rational norm supports are not disjoint.
    if abs(int(C.resultant(U).gcd(C.resultant(V))))==1:
        return 1
    rows=[]
    for P in (U,V):
        for _ in range(r):
            rows.append([P[j] for j in range(r)])
            P=(P*Y)%C
    H=fmpz_mat(rows).hnf()
    assert all(H[i,j]==0 for i in range(r,H.nrows()) for j in range(r))
    return abs(int(prod(H[j,j] for j in range(r))))

def v(n,p):
    d=0
    while n%p==0:
        n//=p
        d+=1
    return d


if __name__=="__main__":
    for q,c,P in [(3,0,(7,17)),(5,0,(7,31,149,151)),(7,0,(97,197)),
                   (5,22656,(151,)),(5,22737,(151,)),(5,150,(151,)),
                   (5,62980,(251,)),(5,62899,(251,))]:
        x,y=inverse_primitive(q,q,c)
        a,b=inverse_primitive(q,q*q,c)
        W,G=x*a,y*b
        assert W%G==0
        if W%q:
            assert real_ideal_index(q,q,c)**2==y
            assert real_ideal_index(q,q*q,c)**2==b
            assert isqrt(G)**2==G
            assert (isqrt(W)**2==W)==(isqrt(W//G)**2==W//G)
        if (q,c)==(5,62899):
            assert not W%q and b==5**25 and isqrt(b)**2!=b
        for p in P:
            _,(g,h)=replay(q,p,"actual",shift=c,return_ideal=True)
            assert g==v(G,p) and h==v(W//G,p)
        print("exact ideal norm/index", q,c, "bits", W.bit_length(),
              "gcd lower/upper", y,b, "q-unit", bool(W%q),flush=True)
    for q in (11,13):
        print("real index only",q,[real_ideal_index(q,d,0) for d in (q,q*q)],flush=True)
    for n,d in ((225,15),(441,21)):
        W,G=inverse_primitive(None,d,0,n)
        t=real_ideal_index(None,d,0,n)
        assert G==t*t
        print("actual mixed conductor",n,d,"real index",t,flush=True)
    print("real mixed index only",441,147,real_ideal_index(None,147,0,441),flush=True)
