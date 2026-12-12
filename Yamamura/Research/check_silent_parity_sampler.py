"""Optimal sampler for primitive-silent words and #730 singleton application."""
from argparse import ArgumentParser
from hashlib import sha256, sha1
from itertools import product
from pathlib import Path
from math import prod
from runpy import run_path
import sys
from time import monotonic
from resource import getrusage, RUSAGE_SELF

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import factorint, isprime


def sampler(m):
    primes = list(sorted(p for p in factorint(m) if p != 2))
    if not primes:
        return []
    ell = primes[0]
    h = prod(primes)
    # Work in each coset of the order-h subgroup. In its CRT coordinates
    # use one point on every ell-line. Reduce surplus coordinates into 0:
    # each fibre has size 1 except the zero fibre, which has odd size.
    select = []
    for c in range(m//h):
        for u in range(h):
            axes = [u % l for l in primes[1:]]
            if u % ell == sum(a if a<ell else 0 for a in axes) % ell:
                select.append(c + (m//h)*u)
    assert len(select) == m//ell
    return select


def verify_sampler(m):
    sel = sampler(m)
    if not sel:
        return
    X = nmod_poly([0,1],2)
    P = X**m + 1
    D = nmod_poly([1],2)
    for ell in factorint(m):
        if ell == 2:
            continue
        period = m//ell
        D *= X**period+1
        counts = [0]*period
        for t in sel:
            counts[t % period] ^= 1
        assert all(counts)
    assert ((sum((X**t for t in sel),nmod_poly([],2)) + sum(
         (X**j for j in range(m)), nmod_poly([],2))) % P.gcd(D)) == 0


def phases(q):
    a = [pow(3,k,q) for k in sampler((q-1)//2)]
    result=[t for k in a for t in (k,q-k)]
    assert len(result)==len(set(result))
    return result


def two_site_control():
    # Abstract binary data, not actual harmonic support. The sample is
    # zero at both sites and the two upper reciprocity words cancel.
    m=56
    X=nmod_poly([0,1],2)
    C=X**m+1
    Q=((X**7+1)//(X+1))**8
    D=X**8+1
    H=X**12+1
    assert pow(3,12,113)==2  # circular-unit quotient frequency
    A=nmod_poly([(0xca8581987ca18b>>j)&1 for j in range(m)],2)
    assert A.gcd(Q)==1
    def inv(P):
        g,b,_=P.xgcd(Q)
        assert g==1 and (b*P)%Q==1
        return b
    # Each site's lower marked label is 0. Upper odd labels are 8,9.
    first,second=X**(m-8),X**(m-9)
    U1 = (inv(D*H)*inv(first+second)*second*A)%Q
    U2 = (inv(D*H)*inv(first+second)*first*A)%Q
    angular=[(H*U)%C for U in (U1,U2)]
    words=[(D*U)%C for U in angular]
    assert all(U(1)==0 for U in angular)
    assert all(w.gcd(Q)==1 for w in words)
    assert (words[0]+words[1])%C==A
    assert (first*words[0]+second*words[1])%C==0
    assert all(j not in sampler(m) for j in (8,9))
    print("two-site binary control: actual residual row, sample empty, both angular profiles nontrivial",flush=True)


PINS = {
    "check_aligned_237_lift.py":"8d3b2b79f2815d45a70cda77a0ebe9add65f312c16cc8bda439dca0d0c30f908",
    "check_exact_upper_primitive.py":"8e93a37bef02d0732508d9bf42300c0fbe787052db08d1d3bc6ade5e282063ae",
    "check_q113_lower_anchor.py":"f5a91fa3f7faadef340fcef06b063a0a29722c686c90af4a6581f36c2a19ec4c",
    "check_q113_modular_cross.py":"421ef766207ff1d93c1c977274523a000ea573fb46f3306f1bc1d71ad0ac6633",
}


def load_dependencies(d):
    for name,digest in PINS.items():
        assert sha256((d/name).read_bytes()).hexdigest()==digest,name
    sys.path.insert(0,str(d.resolve()))
    return (run_path(str(d/"check_q113_lower_anchor.py")),
            run_path(str(d/"check_exact_upper_primitive.py")),
            run_path(str(d/"check_aligned_237_lift.py")))


def lifted_controls(b):
    # The exact tame-1 bundled norm distinguishes a positive even cap
    # from an odd cap; reduction modulo p alone cannot do this.
    q,p=7,197
    assert isprime(p) and p%(q*q)==1
    M=p**3
    theta=next(x for x in range(2,p) if pow(x,q*q,p)==1 and pow(x,q,p)!=1)
    theta=pow(theta,p*p,M)
    assert pow(theta,q*q,M)==1 and pow(theta,q,M)!=1
    R=fmpz(pow(theta,q,M))
    S=fmpz(M)
    powers=b["base_powers"](q,S,R)
    rot=phases(q)
    assert rot==[1,6]
    for d in (1,2):
        z=(theta+p**d)%M
        rows=[]
        expected=1
        for k in rot:
            v=[-z,1]+[0]*(q-2)
            t=b["phase_transport"](q,S,R,k,[v])
            rows.append(t)
            for i in range(q):
                expected=expected*(pow(theta,k+q*i,M)-z)%M
        got=b["fibre"](q,S,R,R,None,1,bundle=rows)
        assert got==expected and got.gcd(S)==p**d
    L=fmpz(1)
    for j in range(1,q*q+1):
        L=L.lcm(j)
    F=b["prepare_harmonic_rows"](q*q,q,L,1)
    expected=1
    for k in rot:
        for i in range(q):
            z=pow(theta,k+q*i,M)
            a=L
            for j in range(1,q*q+1):
                a+=L//j * pow(z,j,M)
            expected=expected*(a%M)%M
    rows=[b["eval_transported"](q,S,k,F,powers) for k in rot]
    assert b["fibre"](q,S,R,R,None,1,bundle=rows)==expected
    print("positive even and odd capped gcd controls; 14 direct harmonic lifted values",flush=True)


def capped113(d, checkpoint, stop):
    start = monotonic()
    def mark(*args):
        print(*args,"elapsed",round(monotonic()-start,2),
              "rss KiB",getrusage(RUSAGE_SELF).ru_maxrss,flush=True)
    q=113
    n=q*q
    a,h,b=load_dependencies(d)
    lifted_controls(b)
    W,R=a["anchor"](q,h)
    assert W.bit_length()==2065898 and W%2==1
    old=227*8878411
    S=W//old
    assert S*old==W and S.gcd(fmpz(old))==1 and not S.is_square()
    assert S%12791==3292 and pow(3292,(12791-1)//2,12791)==12790
    R=R%S
    rot=phases(q)
    assert len(rot)==16
    L=fmpz(1)
    for j in range(1,n+1):
        L=L.lcm(j)
    mark("unfactored residual",S.bit_length(),"phases",rot)
    table=b["prepare_harmonic_rows"](n,q,L,1)
    powers=b["base_powers"](q,S,R)
    done,seed=0,None
    if checkpoint:
        read,save=b["checkpoint_io"](checkpoint,q,S,R,1,rot)
        if checkpoint.exists():
            done,seed=read()
    def rows():
        for k in rot[done:]:
            yield b["eval_transported"](q,S,k,table,powers)
    def record(i,B):
        count=done+i
        if checkpoint:
            save(count,B)
        mark("phase product built",count,"of",len(rot))
        if stop==i and count<len(rot):
            raise SystemExit(0)
    v=b["fibre"](q,S,R,R,None,1,bundle=rows(),seed=seed,on_product=record)
    G=S.gcd(v)
    mark("actual sampled gcd bits",G.bit_length(),"square",G.is_square(),
         "gcd",str(G) if G.bit_length()<512 else "large")
    return G


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument('--deps',type=Path)
    cli.add_argument('--checkpoint',type=Path)
    cli.add_argument('--stop-after',type=int)
    args=cli.parse_args()
    assert not args.stop_after or (args.checkpoint and args.stop_after>0)
    for m in (2,4,7,8,21,56,119,476,120,8*3**2*5*7,2*3*5*7*11):
        verify_sampler(m)
    assert [len(phases(p)) for p in (113,953)]==[16,136]
    print("sampler checks pass, exact phase counts 16 / 136",flush=True)
    two_site_control()
    if args.deps:
        assert capped113(args.deps,args.checkpoint,args.stop_after) == 1
