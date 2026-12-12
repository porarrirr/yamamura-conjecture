"""Actual 953² mixed Hilbert projection at the split lower anchor."""
from hashlib import sha256
from math import lcm,gcd
from flint import nmod_poly
from sympy import isprime, primerange


def rot(x,s,m):
    s%=m
    return ((x<<s)|(x>>(m-s)))&((1<<m)-1)


def fold(word,length,source):
    out=0
    for i in range(source):
        out^=((word>>i)&1)<<(i%length)
    return out


def project(x,m=119):
    # First fold along the 2-Sylow subgroup, then remove both odd
    # proper-period sectors by translating by elements of orders 7,17.
    x=fold(x,m,952)
    x^=rot(x,136,m)
    return x^rot(x,56,m)


def guard_projection():
    # Each proper period is killed. Checking the shifted class-sum basis
    # proves this for all binary words of that period.
    m=952
    for p in (2,7,17):
        period=m//p
        for j in range(period):
            basis=sum(1<<(j+i*period) for i in range(p))
            assert project(basis)==0
    print("all three proper-period bases vanish",flush=True)


def low_support():
    q=953;n=q*q
    checked=0;hits=[]
    for p in primerange(3,n+1):
        if p%q!=1:
            continue
        P=p
        while P*p<=n:
            P*=p
        b=n//P
        if b<=1:
            continue
        checked+=1
        H=nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
        X=nmod_poly([0,1],p)
        D=H.gcd(X.pow_mod(n,H)-1)
        if D(1)==0:D//=X-1
        if D.degree():hits.append((p,D))
    X=nmod_poly([0,1],1907)
    assert hits==[(1907,(X-1461)*(X-1094))]
    assert checked==39
    print("fully split lower controls through degree",checked,"only 1907",flush=True)


def anchor():
    q,p=953,1907
    n=q*q
    assert isprime(q) and isprime(p) and p%q==1 and p%n!=1
    b=n//p
    assert b==476 and p*p>n
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    r=X.pow_mod(q,H)
    lead=int(H[b])
    m=p*p
    divides={}
    for root,digit in ((1461,551),(1094,404)):
        w=pow(root,p,m)
        assert pow(w,q,m)==1
        result=p
        z=1
        for j in range(1,n+1):
            z=z*w%m
            coeff=pow(j//p,-1,m) if j%p==0 else p*pow(j,-1,m)
            result=(result+coeff*z)%m
        assert result==digit*p
        divides[root]=digit
    lower=[];top=[]
    for k in range(q-1):
        x=pow(1461,pow(3,k,q),p)
        if x in divides:
            lower.append(k)
        assert (int(H(x))==0)==(x in divides)
        D=r-x
        v=int(H.resultant(D))*pow(lead,q-D.degree(),p)%p
        if k in (0,1,2,3,4,5,8,20,q-2):
            assert v==int((X**q-x).resultant(H))
        assert v
        top.append(int(pow(v,(p-1)//2,p)!=1))
    assert lower==[0,805]
    # Mixed Hilbert word: upper is all units at this actual anchor.
    raw=sum((sum(top[(j+k)%(q-1)] for j in lower)%2)<<k for k in range(q-1))
    tests=[]
    for n in (8,56,136,952):
        f=0
        for k in range(q-1):
            f^=((raw>>k)&1)<<(k%n)
        f=(f^(f>>(n//2)))&((1<<(n//2))-1)
        if n%7==0:f^=rot(f,n//7,n//2)
        if n%17==0:f^=rot(f,n//17,n//2)
        tests.append((n,f.bit_count()))
    projected=project(raw)
    assert fold(project(raw,476),119,476)==projected
    assert projected==int("7ee7500ee2af8fdd53f742010357e9",16)
    assert projected.bit_count()==64
    Y=nmod_poly([0,1],2)
    primitive=((Y**119+1)*(Y+1))//((Y**17+1)*(Y**7+1))
    W=nmod_poly([(projected>>i)&1 for i in range(119)],2)
    # Every primitive odd-frequency factor sees the actual anchor.
    degree=primitive.degree()
    assert degree==96 and primitive.gcd(W).degree()==0
    r=fold(sum(1<<i for i in lower),119,952)
    assert r==1+(1<<91)
    print("anchor labels",lower,"quotient weights",tests,flush=True)
    print("raw",raw.bit_count(),"projected",projected.bit_count(),
          "hex",hex(projected),
          "primitive gcd",primitive.gcd(W),
          "sha256",sha256(projected.to_bytes(15,"little")).hexdigest(),flush=True)
    return projected


def recurrence_inputs():
    q,p=953,1907
    n=q*q
    b=n//p
    G=nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)
    scalar,F=G.factor()
    prod=nmod_poly([scalar],p)
    for f,r in F:
        prod*=f**r
    assert prod==G
    degrees=sorted((f.degree(),r) for f,r in F)
    assert degrees==[(1,1)]*4+[(2,1)]*3+[(3,1)]*2+[(8,1),(451,1)]
    D=lcm(*(p**d-1 for d,_ in degrees))
    assert D.bit_length()==5013 and D%q==0 and gcd(D//q,q)==1
    assert 476*p<n-1<n+1<477*p and pow(n,-1,p)==4
    assert [[(d-1-cut*pow(n,-1,p))%p for d in (551,404)]
            for cut in (0,1)]==[[550,403],[546,399]]
    split=[r for r in primerange(3,n+1) if r%q==1]
    assert all(r>q and r%n!=1 and (n//r)<q for r in split)
    print("recurrence inputs: modulus",D.bit_length(),"bits,",
          len(split),"split primes to preserve; two nonzero lift variants",flush=True)


if __name__=="__main__":
    guard_projection()
    low_support()
    anchor()
    recurrence_inputs()
