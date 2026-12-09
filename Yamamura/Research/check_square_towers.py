"""Exact checks for variable-prime square towers (SymPy 1.14.0)."""
from math import lcm, isqrt
from sympy import Poly, Symbol, ZZ, GF, primerange

x = Symbol('x')

def monic_geometric(m, domain):
    return Poly.from_list([1]*m, x, domain=domain)

def base(m):
    L = lcm(*range(1,m+1))
    A = Poly.from_dict({(j,): L//j for j in range(1,m+1)}, x, domain=ZZ)
    B = int(monic_geometric(m,ZZ).resultant(A))
    C = int(A.eval(1))
    return L,B,C

def char(a,p):
    r=pow(a%p,(p-1)//2,p)
    return -1 if r==p-1 else r

def check(m,p,a):
    # Direct degree-n computation; no compressed G_m polynomial used here.
    n=m*p**a
    q=p**a
    # p>m, so q is the largest p-power <=n. For each k, reduce q/k.
    coeff={ (0,): q%p }
    for k in range(1,n+1):
        v=0; u=k
        while u%p==0:
            v+=1; u//=p
        coeff[(k,)]=pow(p,a-v,p)*pow(u,-1,p)%p
    A=Poly.from_dict(coeff,x,domain=GF(p))
    R=int(monic_geometric(n,GF(p)).resultant(A))%p
    L,B,C=base(m)
    X=B*pow(L,-(m-1),p)%p
    Y=C*pow(L,-1,p)%p
    expected=pow(X,q,p)*pow(Y,q-1,p)%p
    assert R==expected,(m,p,a,R,expected)
    return R

if __name__=='__main__':
    L,B,C=base(9)
    assert (L,B,C)==(2520,306236856729921117043081411,7129)
    assert B%8==3
    for p in [11,17,23,31,41,43,47,53,59]:
        assert char(B,p)==-1 and C%p!=0
    for p in [13,19,29,61]:
        assert char(B,p)==1 and C%p!=0
    print('m=9: nine nonsquare and four square unit classes checked')
    count=0
    for m in [1,3,5,7,9]:
        for p in primerange(max(3,m+1),32):
            for a in [1,2]:
                if m*p**a<=400:
                    check(m,p,a);count+=1
    for p in [11,13,17]:
        check(9,p,2);count+=1
    print(f'{count} independent full-degree modular resultants matched')
    for m in [9,25,49,81,121]:
        L,B,C=base(m); Q=1<<(m.bit_length()-1)
        t=(L//Q)**(m-1)
        r=B*pow(t,-1,8)%8
        idx=(4*(m-Q))//Q
        assert r==[3,7,1,5][idx],(m,r)
        print('base',m,'mod8',r,'dyadic witness',r!=1)
        assert B>0 and isqrt(B)**2 != B
        print('base',m,'integer resultant nonsquare by exact isqrt')

# Direct computation in GF(l)[X]/(H), independent of any congruence
# progression used in the prime-square obstruction proof.
def prime_square_residue(p,l):
    n=p*p; q=1
    while q*l<=n: q*=l
    assert q>1
    H=Poly.from_dict({(j,):pow(j,-1,l) for j in range(1,n//q+1)},x,domain=GF(l))
    one=Poly(1,x,domain=GF(l)); zero=Poly(0,x,domain=GF(l))
    v=Poly(x,x,domain=GF(l)).rem(H)
    u,s=one,zero
    w,t=v,one
    k=n
    while k:
        if k&1:
            s=(s+u*t).rem(H); u=(u*w).rem(H)
        t=(t+w*t).rem(H); w=(w*w).rem(H)
        k//=2
    if s.is_zero: return 0
    return (pow(int(H.LC()),n-1-int(s.degree()),l)*int(H.resultant(s)))%l

if __name__=='__main__':
    S=[3,5,7,11,13]
    for p in primerange(17,10000):
        n=int(p)**2; Q=1<<(n.bit_length()-1)
        if not 6*Q<=4*n<7*Q: continue
        residues=[prime_square_residue(int(p),l) for l in S]
        if all(char(r,l)==1 for r,l in zip(residues,S)):
            print('prime square locally square at 2,3,5,7,11,13 and its base prime:',p,n,'odd-prime residues',residues)
            assert (p,n,residues)==(29,841,[1,1,1,5,4])
            assert prime_square_residue(29,19)==3 and char(3,19)==-1
            break
    else: raise AssertionError('no example in range')
