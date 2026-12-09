"""Exact fixed-multiplier odd-orbit filters; Python 3 / SymPy.
Run: python3 composite_multiplier_odd_orbit_filter.py [bound]
"""
import math, sys
import sympy as s
X=s.symbols('x')
MS=(121,143)

def strip(n,m):
    assert n>0
    for p in s.primerange(2,m+1):
        while n%p==0:n//=p
    return n

def filters(m):
    L=math.lcm(*range(1,m+1))
    H=s.Poly(sum(L//k*X**k for k in range(1,m+1)),X)
    records=[]
    for d in s.divisors(m)[1:]:
        P=s.Poly(s.cyclotomic_poly(d,X),X); B=H.rem(P)
        N=strip(abs(int(P.resultant(B))),m)
        exc={}
        count=0
        for k in range(2,d):
            if math.gcd(k,d)!=1:continue
            o=int(s.n_order(k,d))
            if o==2 or not s.isprime(o) or k!=min(pow(k,i,d) for i in range(1,o)):continue
            count+=1
            C=s.Poly(sum(int(c)*X**((i[0]*k)%d) for i,c in B.terms()),X).rem(P)
            g=math.gcd(N,abs(int(P.resultant(B+C))))
            if g>1:g=math.gcd(g,abs(int(P.resultant(B+2*C))))
            if g>1:exc[k]=g
        print("  layer",d,"bits",N.bit_length(),"prime-order subgroups",count,flush=True)
        records.append((d,N,exc))
    return L,int(H.eval(1)),records

def polypowmod(a,n,b):
    one=s.Poly(1,X,modulus=b.get_modulus())
    a=a.rem(b); out=one
    while n:
        if n&1:out=(out*a).rem(b)
        n//=2
        if n:a=(a*a).rem(b)
    return out

def witness(n):
    for p in s.primerange(3,200):
        if n%p==0 or p>n:continue
        q=p
        while q*p<=n:q*=p
        b=n//q
        # H_b = X*J; product of nontrivial n-th roots is 1 for odd n.
        if b==1: val=n%p
        else:
            J=s.Poly(sum(pow(k,-1,p)*X**(k-1) for k in range(1,b+1)),X,modulus=p)
            T=polypowmod(s.Poly(X,X,modulus=p),n,J)-s.Poly(1,X,modulus=p)
            if J.eval(1)%p==0:
                # Direct quotient G_n mod J via binary geometric sum, no division by X-1.
                g=s.Poly(0,X,modulus=p); a=s.Poly(1,X,modulus=p)
                base=s.Poly(X,X,modulus=p); z=s.Poly(1,X,modulus=p); t=n
                while t:
                    if t&1:g=(g+a*z).rem(J);a=(a*base).rem(J)
                    t//=2
                    if t:z=(z+base*z).rem(J);base=(base*base).rem(J)
            else:
                inv=s.invert(s.Poly(X-1,X,modulus=p),J)
                g=(T*inv).rem(J)
            # Res(G_n,J)=Res(J,G_n)=lc(J)^(n-1-deg g)*Res(J,g).
            val=n*pow(int(J.LC())%p,n-1-max(0,g.degree()),p)*int(J.resultant(g))%p if not g.is_zero else 0
        if pow(val,(p-1)//2,p)==p-1:return p,int(val)
    return None

def direct_control(n,p,expected):
    # Independent explicit normalized polynomial in F_p[X]; reduce both it
    # and the geometric sum modulo the small leading-band polynomial.
    q=p
    while q*p<=n:q*=p
    b=n//q
    if b==1:assert n%p==expected;return
    J=s.Poly(sum(pow(k,-1,p)*X**(k-1) for k in range(1,b+1)),X,modulus=p)
    # Compare G_n mod J by sequential accumulation, independent of binary power.
    if n>100000:return
    g=s.Poly(0,X,modulus=p);xp=s.Poly(1,X,modulus=p);xx=s.Poly(X,X,modulus=p)
    for _ in range(n):g=(g+xp).rem(J);xp=(xp*xx).rem(J)
    val=n*pow(int(J.LC())%p,n-1-g.degree(),p)*int(J.resultant(g))%p
    assert val==expected,(n,p,val,expected)

def main(bound):
    print("Python",sys.version.split()[0],"SymPy",s.__version__,"bound",bound,flush=True)
    primes=list(s.primerange(3,bound+1))
    for m in MS:
        L,I,records=filters(m)
        print('m',m,'identity',I,'exceptions',[(d,E) for d,N,E in records],flush=True)
        assert not any(E for d,N,E in records), records
        unresolved=[]; checked=0; local=[]
        for q in primes:
            n=m*q
            if n%4!=1:continue
            checked+=1
            # q <= m outside filter hypotheses; use independent witness.
            exceptional=q<=m or (I%q==0 and (I+q*L)%(q*q)==0)
            if not exceptional:
                for d,N,E in records:
                    k=q%d
                    if k==1 and N%q==0:
                        exceptional=True;break
            if exceptional:
                w=witness(n)
                if w is None:unresolved.append(q)
                else:
                    local.append((q,*w))
                    direct_control(n,*w)
        print('checked',checked,'independent local',local,'unresolved',unresolved,flush=True)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 10**6)
