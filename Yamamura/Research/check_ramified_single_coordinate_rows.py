"""Finite certificates for actual two-digit harmonic valuation rows."""
from math import isqrt
from fractions import Fraction
from sympy import factorint, divisors

# p, leading digit, unique odd-order split root, order, expected exceptional next digits
CASES = [(47,5,12,23,(18,23,27)), (67,4,14,11,(17,36)), (73,4,4,9,())]

def poly_mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]=(c[i+j]+u*v)%p
    return c

def certificate(p,m,y,D,bad):
    # h_m(X)/X = (1/m)*product listed monic factors
    fs = {47: [[1,1],[-12,1],[-20,-23,1]],67:[[-14,1],[-29,-7,1]],73:[[-4,1],[27,1],[27,1]]}[p]
    prod=[pow(m,-1,p)]
    for f in fs: prod=poly_mul(prod,f,p)
    assert prod==[pow(j,-1,p) for j in range(1,m+1)]
    assert pow(y,D,p)==1 and all(pow(y,D//q,p)!=1 for q in factorint(D))
    for f in fs:
        if len(f)==2 and -f[0]%p!=y:
            assert pow(-f[0]%p,(p-1)//((p-1)&-(p-1)),p)!=1
        if len(f)==3: assert pow((f[1]**2-4*f[0])%p,(p-1)//2,p)==p-1
    P=p*p;t=pow(y,p,P)
    assert pow(t,D,P)==1 and pow(t,p,P)==t
    H=sum(pow(j,-1,P)*pow(t,j,P) for j in range(1,m+1))%P
    assert H%p==0
    C=sum(pow(j,-1,p)*pow(y,j,p) for j in range(1,p))%p
    base=(H//p+C*sum(pow(y,i,p) for i in range(m)))%p
    residues=[];partial=0
    for b in range(p):
        if b:partial=(partial+pow(b,-1,p)*pow(y,b,p))%p
        r=(base+pow(y,m,p)*partial)%p
        # independently compute direct two-digit prefix modulo p^2
        direct=(H+p*sum(pow(j,-1,p)*pow(y,j,p) for j in range(1,m*p+b+1) if j%p))%P
        assert direct==p*r
        residues.append(r)
    assert tuple(i for i,r in enumerate(residues) if not r)==bad
    print(p,m,'t',t,'H/p',H//p,'C',C,'base',base,'bad',bad,'residues',residues)
    return residues

def check_actual(p,m,y,D,bad,s):
    n=s*s;a=0;N=n
    while N%p==0:a+=1;N//=p
    e=0;Q=1
    while Q*p<=n:Q*=p;e+=1
    b=n//(Q//p)-m*p;k=n.bit_length()-1
    assert 6*2**k<=4*n<7*2**k and s%2
    assert D and s%D==0 and sum(factorint(s).values())>=2
    assert n//Q==m and e>=max(2,a+1) and b not in bad
    # The normalized coefficient list at a tame split root uses every relevant index.
    # Choose z so z^(p^(e-1))=t (for split tame order, z=t).
    P=p*p;t=pow(y,p,P)
    h=0
    for j in range(1,n//(Q//p)+1):
        if j%p==0: c=pow(j//p,-1,P)
        else:c=p*pow(j,-1,p)
        h=(h+c*pow(t,j,P))%P
    assert h%p==0 and h%P!=0
    if n<2000000:
        # Independent evaluation of the full normalized polynomial term by term.
        exact=Q%P
        for j in range(1,n+1):
            u=j;v=0
            while u%p==0:u//=p;v+=1
            if e-v<2: exact=(exact+p**(e-v)*pow(u,-1,P)*pow(t,j,P))%P
        assert exact==h
    # All prime-to-p conductors for the p=73 case: the only odd-order
    # nonzero singular residue is y, so all other actual factors are units.
    if p==73:
        assert all((d//p**factorint(d).get(p,0)==D)==(d in [D*p**j for j in range(a+1)]) for d in divisors(n) if d>1)
    print('actual',p,'s',s,'n',n,'a',a,'e',e,'b',b,'normalized/p',h//p)

if __name__=='__main__':
    for case in CASES: certificate(*case)
    for case,roots in zip(CASES,[(115,5405,10923505),(80267,80333,5184795),(1269,7265763,7338033)]):
        for s in roots:check_actual(*case,s)
    print('PASS: 187 next-digit residues and 9 actual hard-degree prefix controls')
