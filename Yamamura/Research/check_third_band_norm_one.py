from math import gcd, isqrt, lcm
import sympy as S

def trace(n,t,p):
    a,b=2,t
    for bit in bin(n)[2:]:
        c,d,e=(a*a-2)%p,(a*b-t)%p,(b*b-2)%p
        a,b=(d,e) if bit=='1' else (c,d)
    return a

def mul(A,B,p):
    return tuple(sum(A[2*i+k]*B[2*k+j] for k in range(2))%p for i in range(2) for j in range(2))

def lucas(n,p):
    A=(1,0,0,1); B=(-3,-12,1,0)
    while n:
        if n&1:A=mul(A,B,p)
        B=mul(B,B,p);n//=2
    return (A[0]+A[3])%p

def resultant(n,p):
    return (pow(2,n,p)+pow(6,n,p)-lucas(n,p))*pow(11,-1,p)%p

def norm_one(n,p,r):
    assert n%2 and n%r==0 and pow(3,r,p)==1 and r%2
    u=pow(3,(r+1)//2,p); t=-3*pow(2*u,-1,p)%p
    return (pow(2,n,p)*(2-trace(n,t,p))*pow(11,-1,p))%p, t, u

def chi(a,p):return int(S.legendre_symbol(a%p,p))

def predicted(r):
    fs=S.factorint(r)
    if len(fs)==1:
        q,a=next(iter(fs.items()))
        return -1 if (pow(q,a,5) in (3,4)) != (pow(q,a-1,5) in (3,4)) else 1
    return -1 if len(fs)==2 and all(q%5 in (2,3) for q in fs) else 1

def hard(n):
    Q=1<<(n.bit_length()-1)
    return 2*n>=3*Q and 4*n<7*Q

x=S.symbols('x'); jc=0; fc=0; cc=0; direct=0; zeros=0
for r in range(1,402,2):
    if gcd(r,15)!=1:continue
    P=(3**r-1)//2; u=pow(3,(r+1)//2,P) if P>1 else 0
    assert int(S.jacobi_symbol(11*(4*u+3),P))==int(S.legendre_symbol(P%11,11))
    C=int(S.cyclotomic_poly(r,x).subs(x,3)) if r>1 else 1
    if r>1:
        assert int(S.jacobi_symbol(11*(4*pow(3,(r+1)//2,C)+3),C))==predicted(r)
    jc+=1
for p0 in S.primerange(5,600):
    p=int(p0)
    if p in (11,13):continue
    r=int(S.n_order(3,p))
    if r%2==0:continue
    for k in range(1,30,2):
        n=r*k; R,t,u=norm_one(n,p,r)
        assert R==resultant(n,p)
        assert R==0 or chi(R,p)==chi(11*(4*u+3),p)
        a,b=2,t; z=1
        for _ in range((n-1)//2):
            z=(z+b)%p; a,b=b,(t*b-a)%p
        assert (2-trace(n,t,p))%p==(2-t)*z*z%p
        fc+=1; zeros+=R==0
        if n<=90 and n>1:
            G=sum(x**i for i in range(n)); Q=2*x*x+3*x+6
            assert int(S.resultant(G,Q,x))%p==R
            direct+=1
for r,p,o,n,e in [(23,47,46,806844025,5),(19,1597,799,12887925625,3),
                   (13,797161,398580,3171961,1),(17,1871,468,12623809,2),
                   (27,433,432,105483997089,4),(19,1597,799,31166318284942801,5)]:
    assert S.isprime(p) and int(S.n_order(3,p))==r
    s=isqrt(n);assert s*s==n and s%2 and n%r==0 and hard(n) and 3*p**e<=n<4*p**e
    R,t,u=norm_one(n,p,r)
    assert R==resultant(n,p) and chi(11*(4*u+3),p)==-1
    assert trace(o,t,p)==2 and all(trace(o//q,t,p)!=2 for q in S.factorint(o))
    assert (R==0)==(n%o==0)
    assert R==0 or chi(R,p)==-1
    print(r,p,o,n,e,R)
    cc+=1
print('PASS',jc,'Jacobi pairs;',fc,'trace/squareclass checks;',zeros,'zeros;',direct,'exact resultants;',cc,'hard-quarter certificates (including singular negative control)')
