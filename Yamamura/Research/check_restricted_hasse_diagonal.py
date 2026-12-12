#!/usr/bin/env python3
"""Check restricted Hasse products, with independent finite-field controls."""
from itertools import combinations
from math import comb, factorial, gcd, isqrt, lcm, prod
from random import Random
from flint import fmpz, fmpz_poly, fmpz_mat

def saturation(a, support):
    """Positive supported part, including full multiplicities."""
    assert support > 0 and support % 2 and a
    b = abs(a)
    while (g := gcd(b, support)) > 1:
        b //= g
    return abs(a)//b

def jac(a, b):
    if b == 1:
        return 1
    ans = int(fmpz(a).jacobi(b))
    assert abs(ans) == 1
    return ans

def restricted(diag, support):
    """Factor-free; diagonal entries are nonzero square-scaled integers."""
    u = [saturation(a, support) for a in diag]
    v = [a//b for a,b in zip(diag,u)]
    total_u = prod(u)
    even = isqrt(total_u)**2 == total_u
    count = sum(x % 4 == 3 for x in u)
    s = (-1 if count*(count-1)//2 % 2 else 1)
    # In the even-valuation branch we never construct prod(v).
    if not even:
        modprod = 1
        for x in v:
            modprod = modprod*x % total_u
        s *= jac(modprod,total_u)
    return s*prod(jac(x,b) for x,b in zip(v,u)), even

def cut(a,p):
    t=0
    while not a%p:
        a//=p;t+=1
    return t,a

def hilbert_odd_pair(a,b,p):
    r,u=cut(a,p);s,v=cut(b,p)
    x=(-1 if r*s%2 else 1)*pow(u,s%2,p)*pow(v,r%2,p)
    return 1 if pow(x,(p-1)//2,p)==1 else -1

def direct(diag,primes):
    return prod(hilbert_odd_pair(a,b,p)
                for a,b in combinations(diag,2) for p in primes)

def gram(n,k):
    L=lcm(*range(1,n+1))
    X=fmpz_poly([0,1])
    A=fmpz_poly([L]+[L//i for i in range(1,n+1)])
    H=X**n-1
    z=((1-X)**k*A%H).coeffs()
    z += [0]*(n-len(z))
    return [[z[-(i+j)%n] for i in range(n-1)] for j in range(n-1)]

def coupled_minor_chains(moments, dimension):
    """Leading chains for V and U=(1-X)V, using the nonzero U pivots."""
    mv=list(map(fmpz,moments))
    assert len(mv)==2*dimension+1
    mu=[a-b for a,b in zip(mv,mv[1:])]
    ds=[fmpz(1)];vs=[fmpz(1)]
    Q=fmpz_poly([1]);R=fmpz_poly()
    X=fmpz_poly([0,1])
    for i in range(dimension):
        D=ds[-1]
        cs=Q.coeffs()
        assert D and Q.degree()==i and cs[-1]==D
        d=sum(a*mu[i+j] for j,a in enumerate(cs))
        e=sum(a*mu[i+j+1] for j,a in enumerate(cs))
        vs.append(sum(a*mv[j] for j,a in enumerate(cs)))
        c=Q[i-1] if i else 0
        num=(X*(D*d)-(D*e+c*d))*Q-d*d*R
        den=D*D
        v=[]
        for a in num.coeffs():
            b,r=divmod(a,den)
            assert r==0
            v.append(b)
        R,Q=Q,fmpz_poly(v)
        ds.append(d)
    assert ds[-1]
    return vs,ds,Q

def chain_diagonal(dets):
    assert dets[0]==1 and dets[-1]
    out=[]
    i=0
    while i+1<len(dets):
        if dets[i+1]:
            out.append(int(dets[i]*dets[i+1]))
            i+=1
        else:
            assert dets[i+2]
            # The pending 2x2 Schur block is hyperbolic.
            z=-int(dets[i]*dets[i+2])
            assert z>0 and isqrt(z)**2==z
            out.extend((1,-1))
            i+=2
    return out

def integral_diagonal(matrix):
    """Symmetric Bareiss; d/p is scaled by p² to the integer d*p."""
    a=[list(map(fmpz,row)) for row in matrix]
    n=len(a);prev=fmpz(1);d=[]
    for k in range(n):
        pivot=next((j for j in range(k,n) if a[j][j]),None)
        if pivot is None:
            i,j=next((i,j) for i in range(k,n) for j in range(i+1,n) if a[i][j])
            # Replace the vector i by i+j; all old diagonal values vanish.
            for l in range(k,n):
                if l!=i:
                    a[i][l]+=a[j][l]
                    a[l][i]=a[i][l]
            a[i][i]=2*a[j][i]  # a[j][j] was zero
            pivot=i
        if pivot!=k:
            a[k],a[pivot]=a[pivot],a[k]
            for row in a:
                row[k],row[pivot]=row[pivot],row[k]
        p=a[k][k];d.append(int(p*prev))
        for i in range(k+1,n):
            for j in range(i,n):
                z=p*a[i][j]-a[i][k]*a[k][j]
                a[i][j],r=divmod(z,prev)
                assert r==0
                a[j][i]=a[i][j]
        prev=p
    return d,prev

def initial_closed_form(n,L,v,u):
    # Rational Jacobi-moment determinants, with the exact rank-one update.
    F=[fmpz(factorial(j)) for j in range(n+1)]
    for i in range(1,(n-1)//2+1):
        for beta,seq in ((1,v),(2,u)):
            alpha=n-beta-2*i+1
            den=num=fmpz(1)
            for j in range(i):
                z=2*j+alpha+beta
                num*=F[j]*F[j+alpha]*F[j+beta]*F[j+alpha+beta]
                den*=(z+1)*F[z]**2
            K=n*comb(n-1,i-1)*comb(n-1,i-1+beta)
            z,r=divmod(L**i*num*(1+K if beta==2 else (-1)**i*(1-K)),den)
            assert r==0 and seq[i]==z
            z1=n*comb(n-1,i-1)*comb(n-1,i)
            z2=n*comb(n-1,i-1)*comb(n-1,i+1)
            assert (i+1)*(1+z2)+(n-1-i)*(1-z1)==n
            if i<(n-1)//2:
                z3=n*comb(n-1,i)*comb(n-1,i+1)
                assert (n-i)*(1+z2)+i*(1-z3)==n
                assert i*(i+1)*(1-z3)-(n-i)*(n-1-i)*(1-z1)==-n*(n-1-2*i)
                z4=n*comb(n-1,i)*comb(n-1,i+2)
                assert i*(i+2)*(1+z4)-(n-i)*(n-2-i)*(1+z2)==-n*(n-2-2*i)

def supported_controls():
    rng=Random(727)
    plist=(3,5,7,11,13,17,19,23)
    for _ in range(256):
        marked=[p for p in plist if rng.randrange(2)]
        C=prod(p**rng.randint(1,5) for p in marked)
        d=[rng.choice((-1,1))*2**rng.randrange(5)*prod(p**rng.randrange(5) for p in plist)
           for _ in range(rng.randint(2,9))]
        for even in (False,True):
            a=d.copy()
            if even:
                a.append(prod(p for p in marked if sum(cut(x,p)[0] for x in a)%2))
            expected=all(sum(cut(x,p)[0] for x in a)%2==0 for p in marked)
            assert restricted(a,C)==(direct(a,marked),expected)
    B=[[0,3,0],[3,0,0],[0,0,0]]
    B[2][2]=7
    d,det=integral_diagonal(B)
    assert det==-63 and direct(d,[3,7])==direct([6,-6,7],[3,7])
    d,det=integral_diagonal([[0,3],[3,0]])
    assert det==-9 and direct(d,[3])==direct([6,-6],[3])
    assert chain_diagonal([1,0,-9])==[1,-1] and direct(d,[3])==direct([1,-1],[3])
    print("512 diagonal controls, arbitrary mixed depths and repeated support moduli")

def controls(large=False):
    # Small complete collision supports independently obtained from full integer
    # multiplication pencils. These supports are used only by the independent reference.
    for n,expected,ps in [(25,(1,-1),(31,)),(49,(1,1),()),(81,(1,1),())]+(
            [(225,(1,1),(3,))] if large else []):
        L=lcm(*range(1,n+1));A=fmpz_poly([L]+[L//i for i in range(1,n+1)])
        G=fmpz_poly([1]*n); X=fmpz_poly([0,1]); R=-A%G; cols=[]
        for i in range(n-1):
            c=R.coeffs();cols.append(c+[0]*(n-1-len(c)));R=R*X%G
        P=fmpz_mat(list(map(list,zip(*cols)))).charpoly()
        C=int(P[0].gcd(P[1]))
        assert saturation(C if C else 1,prod(ps))==C and all(C%p==0 for p in ps)
        signs=[]
        b=(1-X)*A%(X**n-1)
        moments=[b[-j%n] for j in range(2*n-1)]
        v,u,Q=coupled_minor_chains(moments,n-1)
        assert Q==G*u[-1] and u[-1]==v[-1]*n
        half=(n-1)//2
        initial_closed_form(n,L,v,u)
        assert all((x>0)==(i<=half or (i-half)%2==0) for i,x in enumerate(u))
        assert all((x>0)==(i==0 or i%2==1) for i,x in enumerate(v[:half+1]))
        for k,seq in ((1,v),(2,u)):
            g=gram(n,k)
            for d in range(1,min(12,n)):
                assert fmpz_mat([r[:d] for r in g[:d]]).det()==seq[d]
        for k in (2,1):
            mat=gram(n,k)
            seq=u if k==2 else v
            d=chain_diagonal(seq)
            det=seq[-1]
            if n<=81:
                d0,det0=integral_diagonal(mat)
                assert det0==det and direct(d0,ps)==direct(d,ps)
            assert det==P[0]*(n if k==2 else 1)
            got,even=restricted(d,C)
            assert got==direct(d,ps) and even
            signs.append(got)
        assert tuple(signs)==expected
        print("closed-form initial minors", 2*half, "at", n, flush=True)
        print("actual harmonic gram",n,"complete C",C,"signs",tuple(signs),flush=True)

if __name__=="__main__":
    import sys
    supported_controls()
    controls("--large" in sys.argv)
