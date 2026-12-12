"""Anchor subtraction for q=953. Full aggregate rows are independently pinned in #735/#736."""
from itertools import product
from math import gcd,isqrt
from time import monotonic

from flint import fmpz,nmod_poly


def lucas(q):
    a,b=0,1
    for _ in range(q):
        a,b=b,a+b
    return 2*b-a


def combine(weights,rows):
    return tuple(sum(w*r[j] for w,r in zip(weights,rows))%2 for j in range(2))


def lifted_digits(n,p,roots,normalize):
    pp=p*p
    lifts=[pow(z,p,pp) for z in roots]
    assert all(y%p==z and pow(y,n,pp)==1 for y,z in zip(lifts,roots))
    rows=[1 if not normalize else p]
    for j in range(1,n+1):
        if not normalize:
            rows.append(pow(j,-1,pp))
        elif j%p:
            rows.append(p*pow(j,-1,p))
        else:
            rows.append(pow(j//p,-1,pp))
    out=[]
    for y in lifts:
        v=0
        for c in reversed(rows):
            v=(v*y+c)%pp
        w=0
        power=1
        for c in rows:
            w=(w+c*power)%pp
            power=power*y%pp
        assert v==w and v%p==0 and v
        out.append((y,v//p))
    return out


def run():
    tick=monotonic()
    q,p,eta=953,9082091,6048412
    n=q*q
    L,M=lucas(q),2**q-1
    assert L.bit_length()==662 and M.bit_length()==953
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert p==10*n+1 and pow(eta,n,p)==1 and pow(eta,q,p)!=1
    X=nmod_poly([0,1],p)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    G=nmod_poly([1]*n,p)
    assert F.derivative()==G and F.gcd(G)==X-eta
    assert lifted_digits(n,p,[eta],False)==[(59850894917502,3292148)]
    assert gcd(p,L*M)==1
    signs=(int(fmpz(p).jacobi(L)==-1),int(fmpz(p).jacobi(M)==-1))
    assert signs==(1,0)
    u=1907
    assert all(u%d for d in range(2,isqrt(u)+1))
    assert fmpz(u).jacobi(L)==1 and fmpz(u).jacobi(M)==-1
    X=nmod_poly([0,1],u)
    H=nmod_poly([0]+[pow(j,-1,u) for j in range(1,n//u+1)],u)
    G=H.gcd(X.pow_mod(n,H)-1)
    if G(1)==0:
        G//=X-1
    roots=[]
    for h,e in G.factor()[1]:
        assert h.degree()==e==1
        z=-int(h[0])%u
        assert z!=1 and pow(z,q,u)==1
        roots.append(z)
    assert len(roots)==2
    low=lifted_digits(n,u,sorted(roots),True)
    print("the unique signed low exception",u,sorted(roots),low,flush=True)
    assert all(d for _,d in low)
    full=((1,0),(0,1))
    anchor=(0,1)
    residual=tuple(tuple((full[i][j]+signs[i]*anchor[j])%2 for j in range(2)) for i in range(2))
    assert residual==((1,1),(0,1))
    assert (residual[0][0]*residual[1][1]-residual[0][1]*residual[1][0])%2==1

    # Independent exhaustive check of the minimum support, and that the
    # given two rows do not prove three full discriminant witnesses.
    feasible=[]
    for k in range(3):
        for rows in product(((0,1),(1,0),(1,1)),repeat=k):
            for w1 in product((0,1),repeat=k):
                for w2 in product((0,1),repeat=k):
                    if (combine(w1,rows),combine(w2,rows))==residual:
                        feasible.append((k,sum(a!=b for a,b in rows)))
    assert feasible and min(k for k,_ in feasible)==2
    assert min(v for _,v in feasible)==1
    print("anchor signs",signs,"full rows",full,"residual rows",residual,
          "at least three layer primes / at least two full primes, seconds",round(monotonic()-tick,2),flush=True)


if __name__=="__main__":
    run()
