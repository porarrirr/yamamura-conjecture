"""Exact checks for the first three fractional digits (standard library)."""
from math import gcd

def vp(x,p):
    assert x
    a=0
    while x%p==0:x//=p;a+=1
    return a

def coeffs(n,p,K):
    e=0
    while p**(e+1)<=n:e+=1
    M=p**K
    return e,[p**e]+[p**(e-vp(k,p))*pow(k//p**vp(k,p),-1,M)%M for k in range(1,n+1)]

def difference(c,zpowers,p,j,K):
    M=p**K;P=p**j;S=P//p;phi=P-S
    v=[0]*P
    for k,a in enumerate(c):v[k%P]=(v[k%P]+a*zpowers[k%len(zpowers)])%M
    v[0]=(v[0]-sum(v))%M
    for i in range(S):
        for l in range(p-1):v[i+l*S]=(v[i+l*S]-v[i+phi])%M
    h=[]
    for a in reversed(v[:phi]):
        h=[(a+(h[0] if h else 0))%M]+[(h[i]+h[i-1])%M for i in range(1,len(h))]+([h[-1]] if h else [])
    return min((phi*vp(a,p)+i for i,a in enumerate(h) if a),default=phi*K)

def split_cases():
    count=[0,0,0,0]
    for p,n in [(3,9),(7,21),(7,441),(11,33),(37,12321),(59,1711),(83,3403)]:
        a=vp(n,p);r=n//p**a;K=8;M=p**K;e,c=coeffs(n,p,K)
        for x in range(1,p):
            if pow(x,r,p)!=1:continue
            z=pow(x,p**(K-1),M)
            zp=[pow(z,k,M) for k in range(p-1)]
            H=sum(pow(x,b,p)*pow(b,-1,p) for b in range(1,p))%p
            lam=1 if x==1 or H else 3
            for j in range(1,a+1):
                phi=(p-1)*p**(j-1);T=e+a-2*j+(1 if x==1 else 2)
                w=difference(c,zp,p,j,K)
                assert w==phi*T+lam*p**(j-1),(p,n,x,j,w,phi*T+lam*p**(j-1))
                count[0 if x==1 else lam]+=1
    return count

def nonsplit_cases():
    # primitive cube root in the unramified quadratic ring at p=11;
    # x^2+x+1=0, so powers have exact coefficient vectors (1,0),(0,1),(-1,-1).
    p=11;count=0
    for n in [33,99,1089]:
        a=vp(n,p);K=8;e,c=coeffs(n,p,K)
        H=[sum([1,0,-1][b%3]*pow(b,-1,p) for b in range(1,p))%p,
           sum([0,1,-1][b%3]*pow(b,-1,p) for b in range(1,p))%p]
        assert H==[0,0]
        for j in range(1,a+1):
            phi=(p-1)*p**(j-1);T=e+a-2*j+2
            w=min(difference(c,z,p,j,K) for z in ([1,0,-1],[0,1,-1]))
            assert w==phi*T+2*p**(j-1),(n,j,w)
            count+=1
    return count

if __name__=='__main__':
    print('identity / nonzero split / zero split:',split_cases())
    print('zero nonsplit:',nonsplit_cases())
