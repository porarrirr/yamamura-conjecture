"""Exact checks for the two-row harmonic resultant certificate."""
from argparse import ArgumentParser
from math import factorial, gcd, lcm

from flint import fmpq_poly, fmpz_poly, nmod_poly


def primes_through(n):
    flags = bytearray(b"\x01") * (n+1)
    for p in range(2,n+1):
        if flags[p]:
            yield p
            if p*p <= n:
                flags[p*p::p] = bytes((n-p*p)//p+1)


def row(b,t,i,constant=False):
    den = list(range(i,b+1,t))
    if constant:
        assert i==0
        den[0] = 1
    assert den and all(d>0 for d in den)
    D = lcm(*den)
    return [D//d for d in den]


def resultant(a,b):
    return int(fmpz_poly(a).resultant(fmpz_poly(b)))


def special_pair(b,t,Q,j):
    i = (Q-1)%t+1
    assert i != j and i <= b and j <= b
    a,c = row(b,t,i),row(b,t,j)
    m,n = len(a)-1,len(c)-1
    h = (Q-i)//t
    R = resultant(a,c)
    residue = (pow(-1,n*(m-h),Q)*pow(c[-1],m-h,Q)*
               pow(a[h],n,Q)*pow(c[0],h,Q)) %Q
    assert residue != 0 and R%Q==residue
    assert sum(x%Q!=0 for x in a)==1 and a[h]%Q!=0
    assert all(x%Q for x in c)
    # Square the Hadamard bound to stay in integers.
    assert R*R <= (len(a)**n)*(len(c)**m)*b**(4*m*n)
    return R


def rough(x,b):
    assert x>0
    small = factorial(b)
    while (g:=gcd(x,small)) !=1:
        x//=g
    return x


def cut(b,t,primes):
    """Use all Bertrand-pair resultants, deduplicating integer pairs."""
    used, g, pair_count = set(),0,0
    for Q in primes:
        if Q>b:
            break
        if 2*Q<=b:
            continue
        i = (Q-1)%t+1
        for j in range(1,t+1):
            if i==j:
                continue
            pair=tuple(sorted((i,j)))
            if pair in used:
                continue
            used.add(pair)
            g=gcd(g,special_pair(b,t,Q,j))
            pair_count+=1
    assert pair_count>0 and g>0
    return rough(g,b),pair_count


def mixed_cut(b,t,Q,stop_at_one=True,order_polynomial=None):
    i=(Q-1)%t+1
    a=row(b,t,i)
    others=sorted((row(b,t,j) for j in range(1,t+1) if j!=i),
                  key=len,reverse=True)
    if order_polynomial is not None:
        rem=(fmpq_poly(order_polynomial)%fmpq_poly(a)).coeffs()
        D=lcm(*(int(x.denominator) for x in rem))
        others.append([int(x*D) for x in rem])
    L=max(map(len,others))
    bound=(len(a)-1)*(len(others)-1)+1
    assert 1<=bound<=b
    g=0
    for u in range(bound):
        f=fmpz_poly([sum(u**j * c[k] for j,c in enumerate(others) if k<len(c))
                     for k in range(L)])
        # Includes f=0 (degree -1 in FLINT, actual resultant 0).
        R=0 if not f else resultant(a,f)*a[-1]**(L-1-f.degree())
        g=gcd(g,int(R))
        assert g>0   # u=0 selects one Bertrand-certified comparison row
        if stop_at_one and rough(g,b)==1:
            return 1,u+1
    return rough(g,b),bound


def bareiss(A):
    A=[r[:] for r in A]
    s=1
    last=1
    for k in range(len(A)-1):
        r=next((i for i in range(k,len(A)) if A[i][k]),None)
        if r is None:
            return 0
        if k!=r:
            A[r],A[k]=A[k],A[r]
            s=-s
        piv=A[k][k]
        for i in range(k+1,len(A)):
            for j in range(k+1,len(A)):
                numerator=piv*A[i][j]-A[i][k]*A[k][j]
                A[i][j],rem=divmod(numerator,last)
                assert rem==0
            A[i][k]=0
        last=piv
    return s*A[-1][-1] if A else 1


def independent_resultant(a,b):
    m,n=len(a)-1,len(b)-1
    M=[]
    for c,h,k in [(a,n,m),(b,m,n)]:
        for i in range(h):
            M.append([0]*i+c[::-1]+[0]*(h-1-i))
    return bareiss(M)


def direct_binomial_remainder(b,t,p,y):
    pol=[0]+[pow(k,-1,p) for k in range(1,b+1)]
    for k in range(b,t-1,-1):
        pol[k-t]=(pol[k-t]+y*pol[k])%p
    return pol[:t]


def identity_controls():
    cases=hits=0
    for p in primes_through(1000):
        if p<=3:
            continue
        observed=not any(direct_binomial_remainder(p-1,3,p,1))
        assert observed == (pow(3,p-1,p*p)==1)
        cases+=1
        hits+=observed
    print("t=3, b=p-1 identity versus base-3 Wieferich:",cases,hits)


def scan(bmax,tmax):
    primes=list(primes_through(bmax))
    pairs=cases=large=mixed_left=mixed_checks=0
    controls=[]
    for b in range(3,bmax+1):
        for t in range(3,min(tmax,b)+1,2):
            # Singleton rows suffice for b<2t.
            if b<2*t:
                continue
            g,count=cut(b,t,primes)
            cases+=1
            pairs+=count
            if g!=1:
                large+=1
                Q=next(q for q in primes if 2*q>b and q<=b)
                gm,num=mixed_cut(b,t,Q)
                mixed_checks+=num
                if gm!=1:
                    mixed_left+=1
                if len(controls)<12:
                    controls.append((b,t,g))
    print("bounds, cases, pairs, surviving rough gcds:",bmax,tmax,cases,pairs,large)
    print("first surviving pairs and rough gcds:",controls)
    print("additional mixed checks and final rough gcds:",mixed_checks,mixed_left)
    return large,controls


def adversarial_controls():
    # A genuine simultaneous row root at p=11; the only value is y=1,
    # which cannot generate a degree-three relative binomial extension.
    b,t,Q,p=10,3,7,11
    A=[row(b,t,i) for i in range(1,t+1)]
    D=[resultant(A[i],A[j]) for i in range(t) for j in range(i+1,t)]
    assert D==[3458180,173756,88] and rough(gcd(*D),b)==11
    polys=list(map(lambda a:nmod_poly(a,p),A))
    assert all(polys[i].gcd(polys[j]).degree()>0
               for i in range(t) for j in range(i+1,t))
    X=nmod_poly([0,1],p)
    assert polys[0].gcd(polys[1]).gcd(polys[2])==X-1
    assert mixed_cut(b,t,Q)==(11,4)
    assert mixed_cut(b,t,Q,order_polynomial=[1,1,1])[0]==1
    assert direct_binomial_remainder(b,t,p,1)==[0,0,0]
    H=nmod_poly([0]+[pow(k,-1,p) for k in range(1,b+1)],p)
    assert H.gcd(X**6+X**3+1)==1
    # The single pair even retains p=1429 in a genuine strict-Q3 band
    # with a potential degree-three primitive 9 orbit. The mixed cut
    # removes it without factoring the original band polynomial.
    p,d=1429,9
    s,k,e=170829,34,3
    n=s*s
    assert s%2 and n%d==0 and n%p
    assert 6*2**k<=4*n<7*2**k
    assert b*p**e<=n<(b+1)*p**e and (p-1)%3==0 and (p-1)%9!=0
    assert D[0]%p==0 and mixed_cut(b,t,Q)[0]%p!=0
    assert mixed_cut(b,t,Q,order_polynomial=[1,1,1])[0]==1
    ys=[y for y in range(2,p) if pow(y,3,p)==1]
    assert len(ys)==2 and all(any(direct_binomial_remainder(b,t,p,y)) for y in ys)
    p,b,t=179,154,3
    rows=[nmod_poly(row(b,t,i),p) for i in range(1,t+1)]
    X=nmod_poly([0,1],p)
    assert rows[0].gcd(rows[1]).gcd(rows[2])==X-103
    assert not any(direct_binomial_remainder(b,t,p,103))
    assert pow(103,89,p)==p-1 and pow(103,2,p)!=1
    # Recovered order 178 = 2*89 is incompatible with odd n.
    assert mixed_cut(b,t,79)[0]==179
    print("adversarial controls: two genuine row roots with inadmissible orders;"
          " actual Q3 conductor cut at p=1429")


def small_controls():
    checked=0
    for b in range(3,34):
        for t in range(3,min(b,11)+1,2):
            for Q in primes_through(b):
                if Q*2<=b:
                    continue
                i=(Q-1)%t+1
                j=1 if i!=1 else 2
                R=special_pair(b,t,Q,j)
                assert R==independent_resultant(row(b,t,i),row(b,t,j))
                checked+=1
    print("independent Bareiss determinants:",checked)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--bmax",type=int,default=128)
    parser.add_argument("--tmax",type=int,default=31)
    args=parser.parse_args()
    small_controls()
    adversarial_controls()
    identity_controls()
    scan(args.bmax,args.tmax)
