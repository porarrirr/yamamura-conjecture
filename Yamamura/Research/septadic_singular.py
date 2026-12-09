"""Finite 7-adic harmonic tree and direct exact checks (no floating point)."""
from math import isqrt
from fractions import Fraction

P=7

def vp(n):
    assert n
    v=0
    while n%P==0:
        n//=P; v+=1
    return v

def tree():
    # Precision falls by one per level; never classify an unknown zero.
    K=10; M=P**K; h=0; nodes={}; result={}
    for n in range(1,P):
        h=(h+pow(n,-1,M))%M
        if h%P==0: nodes[n]=h
    while nodes:
        for n,h in nodes.items():
            assert h and K>=2
            result[n]=vp(h)
        K-=1; M=P**K; new={}
        for n,h in nodes.items():
            v=(h//P+sum(pow(i,-1,M) for i in range(1,P*n+1) if i%P))%M
            for r in range(P):
                if r:v=(v+pow(P*n+r,-1,M))%M
                if v%P==0:new[P*n+r]=v
        nodes=new
    return result

def mulx(v,b):
    return [((v[i-1] if i else 0)-v[-1]*b[i])%P for i in range(len(b))]

def power_check(b,k):
    v=[1]+[0]*(len(b)-1)
    for _ in range(k):v=mulx(v,b)
    assert v==[6]+[0]*(len(b)-1),(b,k,v)

def band(n):
    e=0;q=1
    while q*P<=n:q*=P;e+=1
    return e,n//q,q

def coeffs(n,q,M):
    a=[q%M]
    for k in range(1,n+1):
        u=k; z=q
        while u%P==0:u//=P;z//=P
        a.append(z*pow(u,-1,M)%M)
    return a

def check_ramified(n,J):
    a=vp(n); d=n//P**a; e,m,q=band(n)
    assert n%2==1 and a and m==6 and d%P
    # Obtain t directly from A(1), at a precision above the theorem's bound.
    M=P**(e-a+2)
    C=coeffs(n,q,M); h=sum(C)%M
    assert h and vp(h)<=e-a+1
    t=vp(h)
    # Direct cyclotomic reduction using coefficients, not Taylor expansion.
    for j in range(1,a+1):
        w=P**(j-1); N=P*w; E=N-w
        # Only need residue after division by 7^t.
        mod=P**(t+1); c=[0]*N
        for i,ci in enumerate(C):c[i%N]=(c[i%N]+ci)%mod
        for i in range(E,N):
            z=c[i]
            for r in range(P-1):c[i-E+r*w]=(c[i-E+r*w]-z)%mod
        assert all(ci%P**t==0 for ci in c[:E])
        assert sum(ci//P**t for ci in c[:E])%P!=0
    return t,(P**a-1)*t

def exact_checks():
    import sympy as s
    x=s.symbols('x'); count=0
    for n in range(9,102,4):
        e,m,q=band(n);a=vp(n);d=n//P**a
        H=s.Poly(sum(pow(k,-1,P)*x**k for k in range(1,m+1)),x,modulus=P)
        G=s.Poly(sum(x**i for i in range(d)),x,modulus=P)
        r=int(G.resultant(H))%P
        assert r
        f=s.Poly(1+sum(x**k/s.Integer(k) for k in range(1,n+1)),x)
        D=Fraction(f.discriminant()); v=vp(D.numerator)-vp(D.denominator)
        u=(D.numerator//P**vp(D.numerator))*pow(D.denominator//P**vp(D.denominator),-1,P)%P
        assert v%2==a%2 and u==d*r%P,(n,v,u,d*r%P)
        count+=1
    return count

def main():
    J=tree()
    assert J=={6:2,42:1,48:1,295:1,299:1,337:1,341:1,2096:1,2390:1,14675:1,16731:1,16735:1,102728:1},J
    assert all(isqrt(n)**2!=n for n in J)
    power_check([3,5],24);power_check([5,6,4,3],1200)
    # Two power identities together exclude every nontrivial odd-order root.
    for r in (3,5):assert pow(r,3,7)==6
    print('positive harmonic nodes:',J)
    for n in [301,329,2205,2401*45,49*2209]:
        print('direct ramified blocks:',n,check_ramified(n,J))
    print('exact rational discriminants:',exact_checks())

if __name__=='__main__':main()
