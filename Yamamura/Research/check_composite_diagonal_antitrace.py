"""Exact quadratic packet norms, collision pencil and signed cutoff at 21²."""
from argparse import ArgumentParser
from flint import fmpz_poly, fmpq_poly, fmpq, fmpz, nmod_poly
from fractions import Fraction as Q
from itertools import islice
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from sympy import divisors, mobius, primerange, totient


@lru_cache(None)
def cyclo(d):
    r = fmpz_poly([-1] + [0]*(d-1) + [1])
    for v in divisors(d)[:-1]:
        r = r // cyclo(v)
    return r


def fold(A,d,r,M):
    P = cyclo(d)
    a = ((A % P) * fmpz_poly([0]*((-M)%d)+[1])) % P

    def auto(B,k):
        coeff = [0]*d
        for j,x in enumerate(B):
            coeff[j*k%d] = x
        return fmpz_poly(coeff) % P

    def leg(k):
        return 1 if pow(k%r,(r-1)//2,r)==1 else -1

    ker = {k for k in range(1,d) if gcd(k,d)==1 and leg(k)==1}
    H = {1}
    # Tower norm: multiply the coset representatives of the enlarged
    # subgroup, with coefficients reduced after every multiplication.
    while H != ker:
        g = min(ker-H)
        t = g
        orb = [1]
        while t not in H:
            orb.append(t)
            t = t*g%d
        out = fmpz_poly([1])
        for t in orb:
            out = (out*auto(a,t)) % P
        a = out
        H = {h*t%d for h in H for t in orb}
    z = [0]*d
    for j in range(1,r):
        z[d//r*j] = leg(j)
    b = fmpz_poly(z)%P
    j = next(i for i in range(1,len(b)) if b[i])
    beta = Q(int(a[j]),int(b[j]))
    alpha = Q(int(a[0]))-beta*int(b[0])
    assert all(Q(int(a[i])) == Q(int(b[i]))*beta+(alpha if i==0 else 0)
               for i in range(P.degree()))
    return alpha,beta


def mulE(seq,delta):
    a,b = Q(1),Q(0)
    for x,y in seq:
        a,b = a*x+delta*b*y,a*y+b*x
    return a,b


def normE(B,delta):
    a,b = B
    return a*a-delta*b*b


def packets(n):
    L = lcm(*range(1,n+1))
    A = fmpz_poly([L]+[L//j for j in range(1,n+1)])
    M = 1<<(n.bit_length()-1)
    folds = {}
    norms = {}
    trace = fmpq(0)
    for d in divisors(n)[1:]:
        P = cyclo(d)
        a = A % P
        norm = int(P.resultant(a))
        norms[d] = norm
        folds[d] = {}
        for r in (3,7):
            if d%r==0:
                pair = fold(A,d,r,M)
                assert normE(pair,-r) == norm
                folds[d][r] = pair
        g,inv,_ = fmpq_poly(a).xgcd(fmpq_poly(P))
        assert g == fmpq_poly([1])
        # Tr(zeta_d^i) is the Ramanujan sum.
        for i,v in enumerate(inv):
            h = d//gcd(d,i)
            trace += v*int(mobius(h))*(int(totient(d))//int(totient(h)))
    D = prod(norms.values())
    # W'(0)/W(0) = sum of the inverse critical values.
    assert int(trace.q) == D and D.bit_length() == 279393
    assert D%8==1 and gcd(D,21)==1
    return D,folds,norms


def probe_set(D,folds):
    out = []
    for k in range(16):
        pools = {3:[],7:[]}
        bits = {}
        j=k
        for d,choices in folds.items():
            r=min(choices)
            if len(choices)==2:
                if j&1:
                    r=7
                j//=2
            pools[r].append(choices[r])
            bits[d]=int(r==7)
        B1 = mulE(pools[3],-3)
        B2 = mulE(pools[7],-7)
        assert normE(B1,-3)*normE(B2,-7)==D
        (a,b),(c,d)=B1,B2
        # In Q(sqrt(21)), R=2*(-3)*b*c+2*a*d*sqrt(21).
        S=4*(-3)*(-3*c*c*b*b+7*a*a*d*d)
        assert S.denominator==1 and S
        out.append((int(S),bits))
    return out


def val(N,p):
    e=0
    while N%p==0:
        N//=p
        e+=1
    return e,N%p


def chi(N,p):
    v=pow(N%p,p//2,p)
    assert v in (1,p-1)
    return int(v!=1)


def hilbert(D,S,p):
    if D%p and S%p:
        return 0
    d,u=val(D,p)
    s,v=val(S,p)
    return ((p//2)*d*s+s*chi(u,p)+d*chi(v,p))%2


def sieved_odd_primes(bound):
    base=list(primerange(2,isqrt(bound)+1))
    one=b"\x01"
    for lo in range(3,bound+1,1<<20):
        hi=min(bound+1,lo+(1<<20))
        sieve=bytearray(one*(hi-lo))
        for p in base:
            start=max(p*p,(lo+p-1)//p*p)
            if start<hi:
                sieve[start-lo::p]=b"\x00"*(((hi-1-start)//p)+1)
        i=sieve.find(one)
        while i!=-1:
            yield lo+i
            i=sieve.find(one,i+1)


def checked_prime_divisors(D,B):
    # Batched product/remainder census. The tree is squarefree since
    # the leaves are distinct proved primes from the exact sieve.
    it=iter(sieved_odd_primes(B))
    count=0
    hits=[]
    FF=fmpz(D)
    while batch:=list(islice(it,1024)):
        count+=len(batch)
        layers=[[fmpz(p) for p in batch]]
        while len(layers[-1])>1:
            u=layers[-1]
            layers.append([u[i]*u[i+1] if i+1<len(u) else u[i]
                           for i in range(0,len(u),2)])

        def visit(j,i,divisor):
            d=divisor.gcd(layers[j][i])
            if d==1:
                return
            if j==0:
                assert d==batch[i]
                hits.append(batch[i])
                return
            visit(j-1,2*i,d)
            if 2*i+1<len(layers[j-1]):
                visit(j-1,2*i+1,d)

        visit(len(layers)-1,0,FF)
    return count,hits


def three_prime_singleton():
    # Every diagonal probe is silent here although the full discriminant
    # has odd valuation: this degree has three distinct prime divisors.
    n,p,r=165**2,181,132
    M=1<<(n.bit_length()-1)
    assert 6*M<=4*n<7*M
    assert pow(r,3,p)==1 and r!=1
    X=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(j,-1,p) for j in range(1,n//p+1)],p)
    assert H.gcd(X.pow_mod(n,H)-1)==X-r
    x=pow(r,p,p*p)
    acc=p
    for j in range(1,n+1):
        z,w=j,p
        while z%p==0:
            z//=p
            w//=p
        acc=(acc+w*pow(z,-1,p*p)*pow(x,j,p*p))%(p*p)
    assert acc==73*p
    print("three-prime singleton",n,p,r,acc//p,flush=True)


def transfer(D, norms, assignment, p):
    if chi(-3,p)==0:
        return hilbert(D,prod(W for c,W in norms.items() if assignment[c]==1),p)
    if chi(-7,p)==0:
        return hilbert(D,3*prod(W for c,W in norms.items() if assignment[c]==0),p)
    return 0


def scan(B):
    D,folds,norms=packets(441)
    probes=probe_set(D,folds)
    res=[0]*16
    examined, hits=checked_prime_divisors(D,B)
    support=[]
    for p in (3,7):
        assert all(hilbert(D,S,p)==0 for S,_ in probes)
    assert D%113 and chi(D,113)==1
    assert all(hilbert(D,S,113)==0 for S,_ in probes)
    for p in hits:
        geom=[c for c,W in norms.items() if W%p==0]
        assert len(geom)==1
        d0=geom[0]
        d,_=val(D,p)
        signs={c:chi(W,p) for c,W in norms.items() if c!=d0}
        row=[]
        for S,k in probes:
            bit=hilbert(D,S,p)
            assert bit==transfer(D,norms,k,p)
            is7=k[d0]
            pred=(sum(v*(k[c]^is7) for c,v in signs.items())+chi(3,p)*is7)%2
            assert bit==pred*(d%2)
            row.append(bit)
        support.append((p,d0,d))
        if any(row):
            print("signed",p,d0,d,''.join(map(str,row)),flush=True)
            res=[a^b for a,b in zip(res,row)]
    if B==100000000:
        assert examined==5761454
        assert [p for p,_,_ in support]==[43,103,127,491,883,434827,761671,2328691]
    print("prime count",examined,"total depth support",support)
    print("residual",''.join(map(str,res)),flush=True)
    return ''.join(map(str,res))


if __name__=="__main__":
    ap=ArgumentParser()
    ap.add_argument("--cutoff",type=int,default=1000000)
    args=ap.parse_args()
    three_prime_singleton()
    signature=scan(args.cutoff)
    if args.cutoff==1000000:
        assert signature=="1001100110011001"
    if args.cutoff==100000000:
        assert signature=="0101101010100101"
