from math import gcd, isqrt, lcm
from sympy import Poly, symbols, factor_list, isprime, factorint
import warnings
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)
x = symbols('x')
ROWS = [(347,7,346,945,2,327915,4), (587,5,586,1327,2,465154649,6),
        (1283,5,1282,3681109,4,3914433,4), (9587,6,9586,232473399,4,22087997411,5),
        (11987,5,11986,28995,2,347563065,4)]

def B(p,m):
    return Poly(sum(pow(j,-1,p)*x**(j-1) for j in range(1,m+1)),x,modulus=p)

def geom_mod(n,b):
    # (X^n,G_n) modulo b; exact binary recurrence.
    a=Poly(1,x,modulus=b.get_modulus()); g=Poly(0,x,modulus=b.get_modulus())
    X=Poly(x,x,modulus=b.get_modulus())
    for bit in bin(n)[2:]:
        g=(g*(a+1))%b; a=(a*a)%b
        if bit=='1':
            g=(g+a)%b; a=(a*X)%b
    return g

def char(a,p):
    return {0:0,1:1,p-1:-1}[pow(int(a)%p,(p-1)//2,p)]

def norm_value(n,p,m):
    # For odd n the resultant interchange sign is +1.
    b=B(p,m); g=geom_mod(n,b)
    if g.is_zero:return 0
    return int(b.resultant(g)*pow(m,g.degree()-(n-1),p))%p

def norm_char(n,p,m):
    return char(norm_value(n,p,m),p)

def hard(n):
    q=1<<(n.bit_length()-1)
    return 3*q<=2*n and 4*n<7*q

def main():
    pairs=0
    for p,m,L,s,e,r,f in ROWS:
        assert isprime(p) and L==p-1 and L%4==2 and char(m,p)==-1
        b=B(p,m); roots=[z for z in range(1,p) if b.eval(z)%p==0]
        assert len(roots)==m-1 and 1 not in roots
        u=next(z for z in range(1,L) if z*z%L==L-1)
        def direct(n):
            a=1
            for z in roots:a=a*(pow(z,n,p)-1)*pow(z-1,-1,p)%p
            return char(a,p)
        signs=[direct(s*s) for s in range(1,L) if gcd(s,L)==1]
        assert set(signs)=={-1,1} and signs.count(1)==signs.count(-1)
        for v in range(1,L):
            if gcd(v,L)==1:
                assert direct(v*v)==-direct((u*v)**2);pairs+=1
        for v,j in [(s,e),(r,f)]:
            n=v*v
            assert v%2==1 and n%L==L-1 and m*p**j<=n<(m+1)*p**j and hard(n)
            assert direct(n)==norm_char(n,p,m)==-1
        assert r%p==0 and s%p!=0
        print(p,m,L,len(signs)//2,roots,s*s,e,r*r,f)
    # General reflection including repeated roots and the identity correction.
    controls=repeated=identity=singular=0
    for p in [3,5,7,11,13,17,19,23]:
        for m in range(2,p):
            b=B(p,m); factors=b.factor_list()[1]
            t=sum(a for h,a in factors if h.degree()==1 and h.eval(1)%p==0)
            L=lcm(*(p**h.degree()-1 for h,a in factors if not(h.degree()==1 and h.eval(1)%p==0)))
            for k in [1,3,5,7,9]:
                if t and k%p==0:continue
                # L may be 1 if all roots equal 1; use an even multiple for odd n.
                L=lcm(L,2);n=L-k%L
                if n==0:n=L
                while t and n%p==0:n+=L
                a,c=norm_char(n,p,m),norm_char(k,p,m)
                mult=char((-1)**t*m*(pow(n*pow(k,-1,p)%p,t,p) if t else 1),p)
                assert a==mult*c,(p,m,n,k,t,a,c,mult)
                exact=(-1)**t*pow(m,-n,p)*(pow(n*pow(k,-1,p)%p,t,p) if t else 1)
                assert norm_value(n,p,m)==exact*norm_value(k,p,m)%p
                controls+=1;repeated+=any(a>1 for h,a in factors);identity+=bool(t);singular+=a==0
    # Independently compare full normalized leading coefficients with low-degree resultant.
    direct_count=0
    for p in [3,5,7,11,13,17,19]:
        for s in range(3,16,2):
            n=s*s;q=p
            if q>n:continue
            while q*p<=n:q*=p
            m=n//q
            if m<2:continue
            A=Poly(sum((pow(k//q,-1,p)*x**k if k%q==0 else 0) for k in range(1,n+1)),x,modulus=p)
            G=Poly(sum(x**j for j in range(n)),x,modulus=p)
            assert char(G.resultant(A),p)==norm_char(n,p,m)
            direct_count+=1
    # One exact simultaneous hard-quarter anchor and CRT-compatible square residues.
    p,q=347,587;L,M=346,586;lo=max(7*p**13,5*q**12,3*2**111);hi=min(8*p**13,6*q**12,7*2**110)
    assert lo<hi
    a,b=93,155;period=lcm(L,M)
    r=next(i for i in range(a,period,L) if i%M==b)
    s=isqrt(lo-1)+1;s+= (r-s)%period;n=s*s
    assert lo<=n<hi and hard(n) and norm_char(n,p,7)==norm_char(n,q,5)==-1
    print('pair anchor',s,n,period,r)
    print('PASS',pairs,controls,repeated,identity,singular,direct_count)
if __name__=='__main__':main()
