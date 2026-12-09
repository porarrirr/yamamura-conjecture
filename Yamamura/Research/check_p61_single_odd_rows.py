"""Exact finite certificates for the p=61 odd valuation rows (Python 3, SymPy)."""
from math import isqrt
from sympy import Poly, symbols

P=61
X=symbols('x')
ROWS={3:(42,15,()),4:(16,15,(24,32,37,47)),5:(22,15,(0,5)),
      13:(12,15,()),24:(9,5,(37,)),26:(16,15,(10,46)),
      34:(34,5,(43,)),38:(58,5,(33,)),53:(20,5,(21,37))}

def poly(a): return Poly(a,X,modulus=P)
def modpow(a,k,g):
    v=poly(1)
    while k:
        if k&1: v=(v*a)%g
        a=(a*a)%g; k//=2
    return v

def digits(m,r):
    mod=P*P; z=pow(r,P,mod)
    assert z%P==r and pow(z,P-1,mod)==1
    base=sum(pow(z,a,mod)*pow(a,-1,mod) for a in range(1,m+1))%mod
    assert base%P==0
    h=[0]
    for j in range(1,P): h.append((h[-1]+pow(r,j,P)*pow(j,-1,P))%P)
    c=sum(pow(r,k,P) for k in range(m))*h[-1]+base//P
    return [(c+pow(r,m,P)*h[t])%P for t in range(P)]

def direct(n,e,r):
    mod=P*P; z=pow(r,P,mod); total=pow(P,e,mod)
    for j in range(P,n+1,P):
        a=j; v=0
        while a%P==0: a//=P; v+=1
        if e-v<2: total=(total+P**(e-v)*pow(a,-1,mod)*pow(z,j,mod))%mod
    return total

def hard(n):
    k=n.bit_length()-1
    return 6*(1<<k)<=4*n<7*(1<<k)

def sample(m,d,bad):
    for e in range(2,60):
        q=P**e
        for t in range(P):
            if t in bad: continue
            lo=m*q+t*(q//P); hi=lo+q//P-1
            for k in range(lo.bit_length()-1,hi.bit_length()):
                a=max(lo,3*(1<<k)//2); b=min(hi,7*(1<<k)//4-1)
                if a>b: continue
                s=isqrt(a-1)+1; s+=(-s)%d
                if s%2==0: s+=d
                if s%P==0: s+=2*d
                if s*s<=b:
                    assert hard(s*s) and s%d==0 and s%P and s%2
                    assert s*s//q==m and s*s//(q//P)%P==t
                    return s,e,t
    raise AssertionError('no example')

def main():
    gcd_checks=direct_checks=0
    for m,(r,d,bad) in ROWS.items():
        f=poly(sum(pow(a,-1,P)*X**a for a in range(1,m+1)))
        assert f.eval(r)%P==0
        assert next(k for k in range(1,P) if pow(r,k,P)==1)==d
        g=f
        for a in (0,1,r):
            h=poly(X-a)
            while g.eval(a)%P==0: g=g.exquo(h)
        # No other nonidentity root with odd order and odd field degree.
        # Every such root has minimal degree j <= deg(g), and order dividing
        # the odd part of 61**j-1. This checks without trusting factorization.
        u=modpow(poly(X),15,g); v=poly(1)
        for j in range(1,g.degree()+1):
            v=(modpow(v,P,g)*u)%g
            if j%2:
                assert g.gcd(v-poly(1)).degree()==0
                gcd_checks+=1
        vals=digits(m,r)
        assert tuple(t for t,v in enumerate(vals) if v==0)==bad
        for t in (0,1,30,60,*bad):
            n=m*P**2+t*P+17
            assert direct(n,2,r)==P*vals[t]
            direct_checks+=1
        s,e,t=sample(m,d,bad)
        print(m,r,d,bad,'hard example:',s,s*s,e,t)
    print('PASS',gcd_checks,'odd-order gcd certificates,',len(ROWS)*P,
          'digit values,',direct_checks,'independent full sums')

if __name__=='__main__': main()
