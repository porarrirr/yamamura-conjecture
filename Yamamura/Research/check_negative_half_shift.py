"""Exact independent checks of the negative-half-shift candidate lemma."""
from math import gcd, isqrt
import sympy as S


def G(n):
    return (1 - (-2)**n)//3


def C(d):
    return (1 + 2**d)//3


def char(n, p):
    return int(S.legendre_symbol((1-pow(-2,n,p))*pow(3,-1,p)%p,p))


def band(n,p):
    q=p
    e=1
    while 3*q<=n:
        q*=p
        e+=1
    return e if 2*q<=n<3*q else None


def hard(n):
    q=1<<(n.bit_length()-1)
    return 6*q<=4*n<7*q


def main():
    x=S.Symbol('x')
    parity_checks=0
    for d in range(3,402,2):
        k=(d-1)//2
        g=G(k)
        assert C(d)==1-4*g+6*g*g
        for n in (k,k+d,k+2*d):
            assert gcd(G(n),C(d))==1
            assert S.jacobi_symbol(G(n),C(d))==(-1 if d>=5 else 1)
            parity_checks+=1
    cyclotomic_checks=0
    for d in range(1,152,2):
        if d%3==0 or S.mobius(d)==0:
            continue
        for r in ([d] if d>1 else [])+[9*d]:
            # Choose an odd exponent satisfying 2n+1=0 mod r.
            n=(r-1)//2
            if n%2==0: n+=r
            B=int(S.cyclotomic_poly(r,-2))
            assert S.jacobi_symbol(G(n),B)==-1
            cyclotomic_checks+=1
    # Factor moderate order indices and verify primitive negative characters.
    witnesses=[]
    for r in [9]+list(S.primerange(5,75)):
        B=int(S.cyclotomic_poly(r,-2))
        k=(r-1)//2
        factors=S.factorint(B)
        assert S.prod(p**a for p,a in factors.items())==B
        pp=[int(p) for p,a in factors.items() if p>3 and a%2 and S.n_order(-2,p)==r and char(k,int(p))==-1]
        assert pp,(r,factors)
        witnesses.extend((r,p) for p in pp)
    examples=[]
    for s in range(3,20000,2):
        n=s*s
        for r,p in witnesses:
            if (2*n+1)%r==0 and (e:=band(n,p)):
                assert char(n,p)==-1
                examples.append((n,r,p,e,hard(n),n%p==0))
    # Independently construct p^e F_n over F_p and calculate full resultants.
    direct=0
    for n,r,p,e,_,_ in examples:
        if n>2000: continue
        q=p**e
        A=[0]*(n+1)
        for j in range(1,n+1):
            v=0; t=j
            while t%p==0: t//=p; v+=1
            assert v<=e
            A[j]=pow(t,-1,p) if v==e else 0
        a=S.Poly.from_list(A[::-1],x,modulus=p)
        geom=S.Poly.from_list([1]*n,x,modulus=p)
        result=int(geom.resultant(a))%p
        expected=pow(2,-(n-1),p)*(1-pow(-2,n,p))*pow(3,-1,p)%p
        assert result==expected and S.legendre_symbol(result,p)==-1,(n,p,result,expected)
        direct+=1
    assert (49,9,19,1,True,False) in examples
    # Pointwise obstruction to this restricted route: 2*121+1=3^5.
    assert 2*121+1==3**5 and S.factorint(int(S.cyclotomic_poly(9,-2)))=={3:1,19:1}
    assert band(121,19) is None
    print('Jacobi identities:',parity_checks,'cyclotomic checks:',cyclotomic_checks)
    print('primitive negative pairs:',witnesses)
    print('admissible tuples:',len(examples),'hard:',sum(t[4] for t in examples),'ramified:',sum(t[5] for t in examples),'direct resultants:',direct)
    print('small:',[t for t in examples if t[0]<2000])
    print('hard examples:',[t for t in examples if t[4]][:10])
    print('ramified examples:',[t for t in examples if t[5]][:5])


if __name__=='__main__':
    main()
