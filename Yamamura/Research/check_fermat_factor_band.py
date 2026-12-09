from math import isqrt
from sympy import isprime

FACTORS = {3: (257,), 4: (65537,), 5: (641, 6700417),
           6: (274177, 67280421310721)}

def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1

def trim(a):
    while a and a[-1] == 0: a.pop()
    return a

def rem(a,b,p):
    a = a[:]
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        c = a[-1]*inv % p
        j = len(a)-len(b)
        if c:
            for i, x in enumerate(b):
                if x: a[i+j] = (a[i+j]-c*x)%p
        trim(a)
    return a

def resultant(a,b,p):
    a,b=trim(a[:]),trim(b[:]); z=1
    while b and len(b)>1:
        m,k=len(a)-1,len(b)-1
        r=rem(a,b,p)
        if not r: return 0
        z=z*pow(b[-1],m-len(r)+1,p)%p
        if m*k%2: z=-z%p
        a,b=b,r
    return z*pow(b[0],len(a)-1,p)%p if b else 0

def direct(n,p,e):
    # Independently normalize the rational coefficients of F_n term by term.
    a=[0]*(n+1)
    for k in range(1,n+1):
        j,u=0,k
        while u%p==0: j,u=j+1,u//p
        assert j<=e
        a[k]=pow(p,e-j,p)*pow(u,-1,p)%p
    return resultant([1]*n,a,p)

def C(n,p): return (pow(2,n,p)+1)*pow(3,-1,p)%p

def hard(n):
    b=1<<(n.bit_length()-1)
    return 6*b<=4*n<7*b

checks=0
for a,fs in FACTORS.items():
    f=1
    for p in fs:
        assert isprime(p) and pow(2,1<<a,p)==p-1
        assert p% (1<<(a+1))==1
        f*=p
    assert f==(1<<(1<<a))+1
    p=next(p for p in fs if p%3==2)
    # Exhaust every square-residue class for the relevant order, and test
    # the Jacobi product across the factors, including the p=1 mod 3 case.
    for s in range(1,1<<(a+1),2):
        n=s*s
        if n>1 and v2(n-1)==a:
            assert all(C(n,q)==-pow(3,-1,q)%q for q in fs)
            assert pow(C(n,p),(p-1)//2,p)==p-1
            assert sum(pow(C(n,q),(q-1)//2,q)==q-1 for q in fs)%2==1
            checks+=1
        elif n==1 or v2(n-1)>a:
            assert all(C(n,q)==1 for q in fs)
            checks+=1
    # Find a witness in the difficult dyadic quarter using only exact integers.
    found=None
    for e in range(1,65):
        lo=isqrt(2*p**e-1)+1; hi=isqrt(3*p**e-1)
        for b in ((1<<(a-1))-1, (1<<(a-1))+1):
            s=lo+(b-lo)%(1<<a)
            # Jump to the next hard dyadic interval rather than enumerate huge roots.
            while s<=hi:
                n=s*s
                if hard(n):
                    found=(e,s,n); break
                k=n.bit_length()-1
                base=1<<k
                start=(3*base//2 if 2*n<3*base else 3*base)
                nxt=isqrt(start-1)+1
                s=max(s+(1<<a),nxt+(b-nxt)%(1<<a))
            if found: break
        if found: break
    assert found
    e,s,n=found
    assert v2(n-1)==a and 2*p**e<=n<3*p**e and hard(n)
    assert pow(C(n,p),(p-1)//2,p)==p-1
    print('hard-band example',a,p,e,s,n)

# Direct normalized-resultant controls, including ramified n and p^e with e>1.
cases=[(5,1,11),(5,1,13),(5,2,55),(5,2,65),(7,1,15),(7,1,21-2),
       (17,1,37),(17,2,595),(257,1,729),(257,1,529),(641,1,1313),(641,1,1849)]
for p,e,n in cases:
    assert n%2 and 2*p**e<=n<3*p**e
    assert direct(n,p,e)*pow(2,n-1,p)%p==C(n,p), (p,e,n)
print('PASS',checks,'square-class tests;',len(cases),'direct normalized resultants')
