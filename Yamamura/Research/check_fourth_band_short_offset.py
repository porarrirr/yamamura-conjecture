#!/usr/bin/env python3
"""Replay fourth-band modular checks, using Python 3.13.5/SymPy 1.14.0."""
import math
import sympy as S
x=S.symbols('x')
Q=3*x**3+4*x**2+6*x+12

def mul(a,b,p):
    z=[0]*5
    for i in range(3):
        for j in range(3):
            z[i+j]=(z[i+j]+a[i]*b[j])%p
    inv=pow(3,-1,p)
    for i in (4,3):
        for j,c in enumerate((12,6,4)):
            z[i-3+j]=(z[i-3+j]-z[i]*c*inv)%p
    return tuple(z[:3])

def power(a,n,p):
    r=(1,0,0)
    while n:
        if n&1:
            r=mul(r,a,p)
        a=mul(a,a,p)
        n//=2
    return r

def norm(a,p):
    cols=[mul(a,b,p) for b in ((1,0,0),(0,1,0),(0,0,1))]
    (a,d,g),(b,e,h),(c,f,i)=cols
    return (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%p

def A(n,p):
    v=power((0,1,0),n,p)
    return 3*norm(((1-v[0])%p,-v[1]%p,-v[2]%p),p)%p

def character(v,p):
    return {0:0,1:1,p-1:-1}[pow(v%p,(p-1)//2,p)]

def roots(p):
    return [a for a in range(p) if (3*a**3+4*a*a+6*a+12)%p==0]

def trace(j,s,t,p):
    a,b=2,s
    for _ in range(j):
        a,b=b,(s*b-t*a)%p
    return a%p

def trans(k,h,t,p):
    assert k>=h
    u=(-4*pow(t,-1,p))%p
    s=(-4*pow(3,-1,p)-t)%p
    return 3*(1-pow(t,k+h,p))*(1-pow(u,h,p)*trace(k-h,s,u,p)+pow(u,k+h,p))%p

def direct(n,p,e):
    q=p**e
    G=S.Poly.from_list([1]*n,x,modulus=p)
    coeff=[0]*(n+1)
    for j in range(1,n//q+1):
        coeff[n-j*q]=pow(j,-1,p)
    H=S.Poly.from_list(coeff,x,modulus=p)
    return int(G.resultant(H))%p

def main():
    assert roots(13)==[]
    assert S.discriminant(Q,x)==-24528
    short=towers=full=0
    types={0:0,1:0,3:0}
    squares=0
    for p in S.primerange(7,500):
        if p in (7,73):
            continue
        rr=roots(p)
        types[len(rr)]+=1
        for k in range(5,p,8):
            n=4*p+k
            a=A(n,p)
            if len(rr)==3:
                assert a==A(k+4,p)
            if len(rr)==1:
                assert a==trans(k,4,rr[0],p)
            if p<40:
                assert direct(n,p,1)*25*pow(4,n-1,p)%p==a
                full+=1
            short+=1
        for b in (1,3,5,7):
            for j in range(1,7):
                q=p**j
                n=(2*q+b)**2
                if not (4*q*q<=n<5*q*q):
                    continue
                a=A(n,p)
                if len(rr)==3 or j%6==0 or (len(rr)==1 and j%2==0):
                    assert a==A((b+2)**2,p)
                if len(rr)==1 and j%2:
                    k=b*b+4
                    h=4*b
                    assert a==trans(k,h,rr[0],p)
                towers+=1
    misses=[]
    for s in range(7,1002,2):
        n=s*s
        p=int(S.prevprime((n-1)//4+1))
        hit=False
        while 5*p>n and p>5:
            if p not in (7,73) and character(A(n,p),p)==-1:
                hit=True
                break
            p=int(S.prevprime(p))
        if not hit:
            misses.append(s)
        else:
            squares+=1
    assert A(49,11)==3 and character(3,11)==1
    assert (short,towers,full,squares,misses)==(2658,2149,20,497,[7])
    for b,p,a,v in [(1,47,19,16),(3,47,40,24),(5,131,54,101),
                    (7,257,36,41),(9,131,94,90),(11,47,37,41),
                    (13,47,29,34),(15,197,131,26)]:
        rr=roots(p)
        assert len(rr)==3
        assert A((b+2)**2,p)==a
        assert math.prod(trans(b*b+4,4*b,r,p) for r in rr)%p==v
        assert character(a*v,p)==-1
    print('prime types',types,'short offsets',short,'tower checks',towers,
          'full resultants',full,'square-root witnesses',squares,'misses',misses,
          'independence certificates',8)

if __name__=='__main__':
    main()
