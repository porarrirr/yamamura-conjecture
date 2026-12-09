from math import lcm, log, ceil
import sympy as sp

x=sp.Symbol('x')

def band(n,p):
    power=p
    while power*p<=n: power*=p
    return power, power<=n<2*power

def scaled_coeffs(n,m):
    L=lcm(*range(1,n+1))
    return [L%m]+[(L//i)%m for i in range(1,n+1)]

def direct_norm(n,d,m):
    cs=scaled_coeffs(n,m)
    a=sp.Poly.from_list(cs[::-1],x,domain=sp.ZZ)
    c=sp.Poly(sp.cyclotomic_poly(d,x),x,domain=sp.ZZ)
    return int(c.resultant(a.rem(c)))%m

for q,y in [(7,5),(59,7),(157,11)]:
    assert sp.isprime(q)
    n=q*q;k=n.bit_length()-1
    assert 3*2**k<=2*n and 4*n<7*2**k
    for p in list(sp.primerange(3,y+1))+[q]:
        a,ok=band(n,p);assert ok
        assert [i for i in range(a,n+1,a)]==[a]
        for d in (q,q*q): assert sp.totient(d)%2==0
    print('actual first-band control',q,n,y)

count=0
for q in (5,7,29):
    n=q*q;k=n.bit_length()-1
    assert 3*2**k<=2*n and 4*n<7*2**k
    if q<10:
        for d in (q,q*q):
            assert direct_norm(n,d,8)==1;count+=1
    L=lcm(*range(1,n+1));t=2**(k-2);a=L//(4*t)
    cs=scaled_coeffs(n,8)
    expected={4*t:1,2*t:2,6*t:6,t:4,3*t:4,5*t:4}
    assert all(c==(a*expected.get(i,0))%8 for i,c in enumerate(cs))
for p in (3,5,7):
    for d in (7,49):
        r=direct_norm(49,d,p)
        assert r!=0 and pow(r,(p-1)//2,p)==1;count+=1
print('direct actual modular resultant checks',count)

# Floating point only proposes candidates; accepted checks are integer exact.
for y in (3,5,7):
    ps=list(sp.primerange(3,y+1)); A=y
    cap=1
    for p in ps: cap*=ceil(100*log(p))
    for j in range(1,min(cap,5000)+1):
        k=A*j; z=1<<k
        es=[round(k*log(2)/log(p)) for p in ps]
        if all(abs(k*log(2)-e*log(p))<0.0101 for p,e in zip(ps,es)) and all(99*z<100*p**e<101*z for p,e in zip(ps,es)):
            print('exact recurrence control',y,k,es); break
    else: print('no recurrence control within explicit search cap',y)
