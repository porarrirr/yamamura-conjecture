"""Exact checks of joint full-fiber capacity; no degree coverage claim."""
from math import prod
from sympy import divisors, isprime, n_order, Poly, Symbol, cyclotomic_poly

X = Symbol('X')

def order(p, d):
    return int(n_order(p, d)) if d > 1 else 1

def hard(n):
    k = n.bit_length() - 1
    return 3 * 2**k <= 2*n < 7 * 2**(k-1)

def groups(m, L):
    h, r = divmod(m, L)
    return [(list(range(1,r+1)), h+1)] * bool(r) + [(list(range(r+1,L+1)), h)]

def weight_small(m, L, d, p):
    c, b = d//L, order(p,d//L)
    return [(b*(len(J)+int(c>1 and length % c == 0)), length-1)
            for J,length in groups(m,L)]

def check_example(n,p,L,D,small):
    assert isprime(p) and hard(n) and n%p and all(n%d==0 and d%L==0 and d>L for d in D)
    if small:
        power=p
        while power*p<=n: power*=p
        m=n//power
        assert 0<m<p
    else:
        assert p>n
    for d in D:
        f=order(p,d)
        assert f%2 and f==L*order(p,d//L)
        for J in divisors(d):
            if J==d or f!=J*order(p,d//J): continue
            if small:
                assert all(w<=cap for w,cap in weight_small(m,J,d,p))
            else:
                assert (J+1)*order(p,d//J)<=n//J
    if small:
        ws=[weight_small(m,L,d,p) for d in D]
        out=[(sum(a[i][0] for a in ws),ws[0][i][1]) for i in range(len(ws[0]))]
    else:
        out=[((L+1)*sum(order(p,d//L) for d in D),n//L)]
    assert any(w>cap for w,cap in out)
    print(n,p,L,D,'joint weights/capacities',out)

def check_group_coefficients(p,m,L):
    # Compare the Euler operators coefficient by coefficient with directly
    # inverted harmonic blocks. This does not test any primality theorem.
    for J,h in groups(m,L):
        if not h: continue
        coeff=[pow(prod((L*k+j)%p for j in J)%p,-1,p) for k in range(h)]
        for k,c in enumerate(coeff):
            assert c*prod(L*k+j for j in J)%p==1
            for r in J:
                assert c*prod(L*k+j for j in J if j!=r)%p==pow(L*k+r,-1,p)

def check_large_coefficients(p,n,L):
    M=n//L
    c0=pow(prod(s-L for s in range(1,L))%p,-1,p)
    for r in range(1,L+1):
        assert c0*prod(s-L for s in range(1,L+1) if s!=r)%p==int(r==L)
    for k in range(M):
        c=pow(prod(L*k+s for s in range(1,L+1))%p,-1,p)
        assert c*prod(L*k+s for s in range(1,L+1))%p==1
        for r in range(1,L+1):
            assert c*prod(L*k+s for s in range(1,L+1) if s!=r)%p==pow(L*k+r,-1,p)

def direct_small_gcd(n,p,m,D):
    h=Poly.from_list([pow(i,-1,p) for i in range(m,0,-1)]+[0],X,modulus=p)
    actual=[]
    for d in D:
        phi=Poly(cyclotomic_poly(d,X),X,modulus=p)
        actual.append(h.gcd(phi).degree())
    print('small example direct gcd degrees',actual)
    assert sum(v>0 for v in actual)<len(D)

if __name__=='__main__':
    check_example(441,457,7,(49,147,441),False)
    check_example(25921,25939,23,(3703,25921),False)
    check_example(13689,157,9,(27,351),True)
    check_large_coefficients(457,441,7)
    check_large_coefficients(25939,25921,23)
    check_group_coefficients(157,87,9)
    direct_small_gcd(13689,157,87,(27,351))
    print('PASS: exact order/capacity and coefficient checks')
