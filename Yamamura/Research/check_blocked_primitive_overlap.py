"""All-prime overlap in the actual harmonic pair, using blocked products.

The arithmetic is adapted from PR #719. python-flint 0.9, SymPy 1.14.
"""
from argparse import ArgumentParser
from itertools import combinations
from math import gcd, isqrt, lcm
from resource import getrusage, RUSAGE_SELF
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, primitive_root


def operations(q, k, modulus=None, block=2048):
    n, step = q**k, q**(k-1)
    d = n-step
    m = fmpz(modulus) if modulus is not None else None
    half = m//2 if m is not None else None

    def centered(x):
        return (x+half)%m-half if m is not None else x

    def fold(coeffs):
        full = [fmpz(0)] * n
        for j,v in enumerate(coeffs):
            full[j%n] += v
        return finish(full)

    def finish(full):
        return fmpz_poly([centered(full[i]-full[d+i%step]) for i in range(d)])

    def multiply(a,b):
        length=max(len(a),len(b))
        if length<=block:
            return fold(a*b)
        # Bound the operand sizes of every polynomial convolution. Fold one
        # product at a time, without materializing the total linear product.
        A,B=([fmpz_poly([v[j] for j in range(i,min(len(v),i+block))])
              for i in range(0,len(v),block)] for v in (a,b))
        full = [fmpz(0)] * n
        for i,u in enumerate(A):
            for j,v in enumerate(B):
                w=u*v
                start=block*(i+j)
                for t,c in enumerate(w):
                    full[(start+t)%n]+=c
        return finish(full)

    def twist(a,s):
        full=[fmpz(0)]*n
        for i,c in enumerate(a):
            full[i*s%n]=c
        return finish(full)

    def segment(a,r,s):
        if r==1:
            return a
        x=segment(a,r//2,s)
        p=multiply(x,twist(x,pow(s,r//2,n)))
        return multiply(p,twist(a,pow(s,r-1,n))) if r%2 else p

    return fold,segment,multiply,twist


def xy(poly,q,g):
    a,b,c=poly[0],poly[1],poly[g]
    squares={i*i%q for i in range(1,q)}
    assert all(poly[j]==(b if j in squares else c) for j in range(1,q))
    return a-b,b-c


def field_norm(v,m):
    a,b=v
    return a*(a+b)-m*b*b


def ideal_index(a,b,m):
    x,y=a
    z,w=b
    vectors=((x,y),(m*y,x+y),(z,w),(m*w,z+w))
    return fmpz(gcd(*(i*l-j*k for (i,j),(k,l) in combinations(vectors,2))))


def conjugate(a):
    a,b=a
    return a+b,-b


def exact(q,block,cut=False,carry=False):
    assert q>=3 and isprime(q)
    start=monotonic()
    n=q*q
    g=int(primitive_root(q))
    h=(q-1)//2
    m=((q if q%4==1 else -q)-1)//4
    L=fmpz(lcm(*range(1,n+1)))
    a=fmpz_poly([L+L//n]+[L//j for j in range(1,n)])
    fold,segment,_,_=operations(q,1,block=block)
    alpha=xy(segment(fold(a),h,g*g%q),q,g)
    norm=field_norm(alpha,m)
    assert norm>1 and norm%2 and norm%q
    assert norm==fmpz_poly([1]*q).resultant(fold(a))
    if q==83:
        def mod5(P):
            return nmod_poly([int(v%5) for v in P],5)
        A5=mod5(a)
        K1=nmod_poly([1]*q,5)
        K2=nmod_poly([int(i%q==0) for i in range(n-q+1)],5)
        assert (int(K1.resultant(A5%K1)),int(K2.resultant(A5%K2)))==(3,2)
    print(q,"lower",norm.bit_length(),"mod5",int(norm%5),
          "content",gcd(*alpha),f"{monotonic()-start:.2f}s",flush=True)
    fold2,segment2,mul2,twist2=operations(q,2,norm,block)
    A=fold2(a)
    if carry:
        # Adapt the last-projection optimization of #671. In B*C only
        # residue rows i and -i can reach the invariant coefficient row.
        u=pow(q+1,h,n)
        B=segment2(A,h,q+1)
        C=twist2(mul2(B,twist2(A,u)),u)
        Y=fmpz_poly([0,1])
        row=fmpz_poly([])
        for j in range(q):
            R=fmpz_poly([B[i] for i in range(j,len(B),q)])
            S=fmpz_poly([C[i] for i in range((-j)%q,len(C),q)])
            row+=R*S if not j else Y*(R*S)
    else:
        B=segment2(A,q,q+1)
        assert all(not v for i,v in enumerate(B) if i%q)
        row=fmpz_poly([B[j] for j in range(0,len(B),q)])
    print(q,"upper relative product complete",f"{monotonic()-start:.2f}s",flush=True)
    fold,segment,_,_=operations(q,1,norm,block)
    beta=xy(segment(fold(row),h,g*g%q),q,g)
    F=field_norm(beta,m)%norm
    if q<=7:
        Phi=fmpz_poly([int(i%q==0) for i in range(n-q+1)])
        assert Phi.resultant(a%Phi)%norm==F
    G=norm.gcd(F)
    S,T=[ideal_index(alpha,v,m) for v in (beta,conjugate(beta))]
    assert gcd(norm,S*T)%G==0 and G%S==0 and G%T==0
    result=(int(G),int(S),int(T),not (norm//G).is_square())
    print(q,"ALL",result,f"{monotonic()-start:.2f}s",
          f"peak {getrusage(RUSAGE_SELF).ru_maxrss} KiB",flush=True)
    if cut:
        assert q==83
        cut83(norm,G)
    return result


def negative_control():
    """Exact split model for primitive alignment; not harmonic values."""
    from math import isqrt
    q=41
    m=(q-1)//4
    # Integer coordinates in omega=(1+sqrt(41))/2.
    def el(a,b):
        return a-b,2*b
    def times(v,w):
        a,b=v
        c,d=w
        return a*c+m*b*d,a*d+b*c+b*d
    def square(v):
        return times(v,v)
    a,b,c=el(2051,10),el(8611,98),el(2953,176)
    primes=[field_norm(v,m) for v in (a,b,c)]
    assert primes==[4202501,73755557,7450193]
    for p in primes:
        assert p%1681==1
        assert all(p%d for d in range(2,isqrt(p)+1))
    X=times(times(a,conjugate(b)),square(c))
    Y=times(a,b)
    assert gcd(*X)==gcd(*Y)==1
    assert ideal_index(X,Y,m)==primes[0]
    assert ideal_index(X,conjugate(Y),m)==primes[1]
    D=times(X,Y)
    R=times(conjugate(X),Y)
    assert gcd(*D)==primes[1] and gcd(*R)==primes[0]
    assert field_norm(D,m)==field_norm(R,m)==(primes[0]*primes[1]*primes[2])**2
    assert field_norm(D,m)%16==1
    assert [tuple((a+b*u)%8 for u in (7,2)) for a,b in (X,Y)]==[(5,5),(1,1)]
    print("synthetic square model: both alignments and an independent depth-two defect",flush=True)


def cut83(U, upper_gcd):
    """Cutoff check. For upper odd valuations use #674's order-41 cut."""
    q=83
    n=q*q
    bound=n*n
    sieve=bytearray(b"\1")*(bound//2+1)
    sieve[0]=0
    for p in range(3,isqrt(bound)+1,2):
        if sieve[p//2]:
            lo=p*p//2
            sieve[lo::p]=b"\0"* ((len(sieve)-1-lo)//p+1)
    squares={j*j%q for j in range(1,q)}
    products=[]
    word,count,total=fmpz(1),0,0
    i=sieve.find(1)
    while i>=0:
        p=2*i+1
        if p%q in squares:
            word*=p
            count+=1
            total+=1
            if count==2048:
                products.append(word)
                word,count=fmpz(1),0
        i=sieve.find(1,i+1)
    products.append(word)
    while len(products)>1:
        products=[products[i]*products[i+1] if i+1<len(products)
                  else products[i] for i in range(0,len(products),2)]
    overlap=U.gcd(products[0])
    assert total==1428335 and overlap==167*997*2657
    tail=U//overlap
    assert tail.gcd(overlap)==1 and not tail.is_square()
    contacts=[]
    tested=0
    d=n-q
    for k in range(2,(bound-1)//n+1,2):
        p=k*n+1
        if not isprime(p):
            continue
        tested+=1
        v=[0,1]+[0]*(n-1)
        for j in range(2,n+1):
            v[j]=-(p//j)*v[p%j]%p
        v[0]=1+v[n]
        z=nmod_poly([v[i]-v[d+i%q] for i in range(d)],p)
        K=nmod_poly([int(i%q==0) for i in range(d+1)],p)
        h=z.gcd(K)
        if h.degree():
            assert h.degree()==1
            x=-int(h[0])%p
            w=pow(x,p,p*p)
            assert pow(w,n,p*p)==1
            acc=0
            for j in range(n,0,-1):
                acc=(acc*w+pow(j,-1,p*p))%(p*p)
            v=(1+acc*w)%(p*p)
            assert v%p==0 and v!=0
            contacts.append((p,x,v//p))
    assert tested==424 and contacts==[(978239,469002,803435)]
    # Removing a 4 mod 5 prime preserves the nonresidue upper character.
    assert pow(2*pow(978239,-1,5)%5,2,5)==4
    if upper_gcd==1:
        disposition="both private"
    else:
        disposition="individual layer tails only"
    print("83 cutoff",bound,"eligible lower",total,"split upper",tested,
          "upper contact",contacts,disposition,flush=True)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("q",type=int,nargs="*",default=[7,29,41])
    parser.add_argument("--block",type=int,default=2048)
    parser.add_argument("--cut83",action="store_true")
    parser.add_argument("--carry",action="store_true")
    args=parser.parse_args()
    assert args.block>0
    negative_control()
    for q in args.q:
        info=exact(q,args.block,args.cut83,args.carry)
        if q in (5,7,29,41,59,83):
            assert info==(1,1,1,True)
