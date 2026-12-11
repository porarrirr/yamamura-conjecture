"""Independent cross-packet tests using the pinned top projection from PR #671."""
import argparse
import hashlib
import importlib.util
from math import prod
from resource import RUSAGE_SELF,getrusage
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, sieve, primerange, primitive_root

TOP_BLOB="35fa4a51da2bcafc94591c0dbfb0b6351f2ea256"


def verified_module(path):
    source=path.read_bytes()
    assert hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()==TOP_BLOB
    spec=importlib.util.spec_from_file_location("yamamura_671_top",path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def strip(z,pool):
    r=z
    while (g:=r.gcd(pool))>1:
        r//=g
        pool=g
    return r


def prime_product(primes):
    # Balanced, bounded products rather than one highly unbalanced integer product.
    layer=[fmpz(prod(primes[i:i+512])) for i in range(0,len(primes),512)]
    while len(layer)>1:
        layer=[layer[i]*(layer[i+1] if i+1<len(layer) else 1) for i in range(0,len(layer),2)]
    return layer[0] if layer else fmpz(1)


def list_odd_covered(N,pool,primes):
    d=N.gcd(pool)
    if d==1: return []
    out=[]
    for p in primes:
        if p>d: break
        if d%p: continue
        d//=p
        e=0
        while N%p==0:
            N//=p
            e+=1
        if e%2: out.append(p)
    assert d==1
    return out


def split_jump(q,p):
    assert isprime(p) and (p-1)%q==0 and pow(p,q-1,q*q)!=1
    n=q*q
    mod=p*p
    w=pow(int(primitive_root(p)),(p-1)//q,p)
    w=(w-p*((pow(w,q,mod)-1)//p)*pow(q*pow(w,q-1,p),-1,p))%mod
    assert pow(w,q,mod)==1 and w%p!=1
    scale=1
    while scale*p<=n: scale*=p
    A=[0]*q
    A[0]=scale%mod
    for j in range(1,n+1):
        a=j;b=scale
        while a%p==0: a//=p;b//=p
        A[j%q]=(A[j%q]+b*pow(a,-1,mod))%mod
    prodval=1
    locations=[]
    for k in range(1,q):
        x=pow(w,k,mod)
        F=0
        for a in A[::-1]: F=(F*x+a)%mod
        if F%p==0: locations.append((x%p,F//p))
        prodval=prodval*F%mod
    assert prodval%p==0 and prodval!=0 and len(locations)==1
    return prodval//p,locations


def one(q,M,squared_cutoff=False):
    st=monotonic()
    n=q*q
    assert isprime(q) and 6*(1<<(n.bit_length()-1))<=4*n<7*(1<<(n.bit_length()-1))
    c,(a,b)=M.projected(q)
    assert a.gcd(b)==1
    for p in (101,1009,65537):
        M.compare(q,c,(a,b),p)
    z=[0]*q
    for i,v in enumerate(c): z[i%q]+=v
    V=M.orbit(M.fold(fmpz_poly(z),q,q),int(primitive_root(q))**2%q,(q-1)//2,q,q)
    quad={i*i%q for i in range(1,q)}
    if q%4==3:
        A,B=V[0],V[1]
        assert all(V[j]==(B if j in quad else 0) for j in range(1,q-1))
        k=(q+1)//4
    else:
        j=next(j for j in range(1,q-1) if j not in quad)
        B=-V[j]
        A=V[0]+B
        assert all(V[j]==(0 if j in quad else -B) for j in range(1,q-1))
        k=(1-q)//4
    N0=A*A-A*B+k*B*B
    N1=a*a-a*b+k*b*b
    top=fmpz_poly([int(i%q==0) for i in range(n-q+1)])
    low=fmpz_poly([1]*q)
    assert N0==low.resultant(fmpz_poly(z))
    # Direct finite-field full resultants independently validate the top projection's norm.
    for p in (101,1009,65537,1000003):
        x=nmod_poly([int(v%p) for v in c],p)
        phi=nmod_poly([int(v) for v in top],p)
        assert int(phi.resultant(x))==int(N1%p)
    assert N0>0 and N1>0
    assert N0.gcd(N1)==1
    if q in (41,59):
        p={41:83,59:827}[q]
        z, places=split_jump(q,p)
        print(f"q={q} independent split-jump witness p={p}, divided lower norm={z}, local digits={places}",flush=True)
    pool=fmpz(prod(primerange(2,n+1)))
    R0,R1=strip(N0,pool),strip(N1,pool)
    assert not R0.is_square() and not R1.is_square()
    print(f'q={q} actual norms coprime, bits {N0.bit_length()}/{N1.bit_length()}, '
          f'above-degree parts nonsquare, bits {R0.bit_length()}/{R1.bit_length()}, '
          f'dropped primes from lower/upper: {[p for p in primerange(2,n+1) if N0%p==0]}/'
          f'{[p for p in primerange(2,n+1) if N1%p==0]}, elapsed={monotonic()-st:.3f}, '
          f'peak RSS={getrusage(RUSAGE_SELF).ru_maxrss} KiB',flush=True)

    if squared_cutoff:
        cutoff=n*n
        primes=list(sieve.primerange(2,cutoff+1))
        pool=prime_product(primes)
        lows=list_odd_covered(N0,pool,primes)
        highs=list_odd_covered(N1,pool,primes)
        R0,R1=strip(N0,pool),strip(N1,pool)
        assert not R0.is_square() and not R1.is_square()
        if q in (41,59):
            assert lows==[{41:83,59:827}[q]] and highs==[]
        print(f'q={q} cutoff={cutoff} primes={len(primes)} '
              f'odd full primes from lower/upper {lows}/{highs}, '
              f'residual square flags={R0.is_square()}/{R1.is_square()}, '
              f'elapsed={monotonic()-st:.3f} peak RSS={getrusage(RUSAGE_SELF).ru_maxrss} KiB',flush=True)


if __name__=='__main__':
    from pathlib import Path
    parser=argparse.ArgumentParser()
    parser.add_argument('--top-checker',type=Path,required=True)
    parser.add_argument('--squared-cutoff',action='store_true')
    parser.add_argument('q',type=int,nargs='*',default=[41,59])
    args=parser.parse_args()
    M=verified_module(args.top_checker)
    for q in args.q or [41,59]:
        one(q,M,args.squared_cutoff)
