#!/usr/bin/env python3
"""Independent modular determinants for nonidentity ramified Taylor depths."""


def val(x, p):
    if not x:
        return float("inf")
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def rem(a, b, mod):
    a = a[:]
    while len(a) >= len(b):
        c = a[-1]
        k = len(a) - len(b)
        for j, x in enumerate(b):
            a[k+j] = (a[k+j]-c*x) % mod
        a.pop()
    return a + [0]*(len(b)-1-len(a))


def exact_probefactor(a, b):
    a = a[:]
    q = [0]*(len(a)-len(b)+1)
    while len(a) >= len(b):
        c = a[-1]
        k = len(a)-len(b)
        q[k] = c
        for j, x in enumerate(b):
            a[k+j] -= c*x
        a.pop()
    assert not any(a)
    return q


def determinant(a):
    a = [list(row) for row in a]
    sign, prev = 1, 1
    for k in range(len(a)-1):
        pivot = next((j for j in range(k, len(a)) if a[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            sign = -sign
        z = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                a[i][j], r = divmod(a[i][j]*z-a[i][k]*a[k][j], prev)
                assert r == 0
            a[i][k] = 0
        prev = z
    return sign*a[-1][-1]


def norm_data(a, cyclo, p, precision):
    """Remove a coefficient power of p and independently take its norm."""
    z = rem(a, cyclo, p**precision)
    u = min(val(x,p) for x in z)
    assert u < precision
    mod = p**(precision-u)
    z = [x//p**u for x in z]
    cols = []
    for _ in range(len(z)):
        cols.append(z)
        z = rem([0]+z, cyclo, mod)
    norm = determinant(list(zip(*cols))) % mod
    v = val(norm,p)
    assert v < precision-u
    return u*(len(cyclo)-1)+v, norm//p**v % p


def cyclo_prime_power(p,h):
    step = p**(h-1)
    return [int(j%step == 0) for j in range((p-1)*step+1)]


def lift_root(root,n,p,precision):
    for k in range(2,precision+1):
        m = p**k
        root = (root-(pow(root,n,m)-1)*pow(n*pow(root,n-1,m),-1,m))%m
    assert pow(root,n,p**precision)==1
    return root


def degree_e(n,p):
    e = 0
    while p**(e+1)<=n:
        e += 1
    return e


def folded(n,p,r,m,mod,x=1):
    """Fold B_N(xY) modulo Y**m-1 using actual coefficients of F_N."""
    N, e = n*p**r, degree_e(n,p)
    a = [0]*m
    a[0] = p**(e+r)
    power = 1
    for j in range(1,N+1):
        power = power*x % mod
        v = val(j,p)
        a[j%m] = (a[j%m]+power*p**(e+r-v)*pow(j//p**v,-1,mod))%mod
    return a


def split_case(n,p,r,h,x0,kappa):
    precision = max(15, p**(h-1)*kappa+10)
    mod=p**precision
    x=lift_root(x0,n,p,precision)
    y=p**h
    a=folded(n,p,r,y,mod,x)
    scalar = sum(a)%mod
    diff=a[:]
    diff[0] = (diff[0]-scalar)%mod
    q=cyclo_prime_power(p,h)
    w=pow(x0,p**(h-1),p)
    log=sum(pow(w,j,p)*pow(j,-1,p) for j in range(1,p))%p
    assert kappa==(1 if log else 3)
    integer=degree_e(n,p)+2*(r-h)+2
    fractional=(len(q)-1)*integer+kappa*p**(h-1)
    assert norm_data(diff,q,p,precision)==(fractional,1)
    actual=norm_data(a,q,p,precision)
    assert actual==(min(fractional,(len(q)-1)*val(scalar,p)),1)
    print(f"split n={n}, p={p}, r={r}, h={h}, kappa={kappa}: difference={fractional}, actual={actual[0]}")


def quadratic_case(r,h):
    p,n,kappa,precision = 11,3,2,20
    m=p**h
    mod=p**precision
    q=cyclo_prime_power(p,h)
    composed=[0]*(3*(len(q)-1)+1)
    for j,z in enumerate(q):
        composed[3*j]=z
    cyclo=exact_probefactor(composed,q)
    # X=xi*eta, xi=X**A with A=0 mod p^h and 1 mod 3.
    A=m*pow(m,-1,3)
    a=folded(n,p,r,n*m,mod)
    scalar=[0]*(n*m)
    for j,z in enumerate(a):
        i=(j*A)%(n*m)
        scalar[i]=(scalar[i]+z)%mod
    diff=[(a[j]-scalar[j])%mod for j in range(n*m)]
    log=[0]*3
    for j in range(1,p):
        log[j%3]=(log[j%3]+pow(j,-1,p))%p
    assert rem(log,[1,1,1],p)==[0,0] and p%3==2
    E=degree_e(n,p)+2*(r-h)+2
    expected=(len(cyclo)-1)*E+2*kappa*p**(h-1)
    assert norm_data(diff,cyclo,p,precision)==(expected,1)
    # Independently get B_N(xi) by folding its actual coefficients modulo Q_3.
    v=min(val(z,p) for z in rem(folded(n,p,r,3,mod),[1,1,1],mod))
    actual=norm_data(a,cyclo,p,precision)
    assert actual==(min(expected,(len(cyclo)-1)*v),1)
    print(f"quadratic n=3, p=11, r={r}, h={h}, kappa=2: difference={expected}, actual={actual[0]}")


def shifted_poly_at_one(a,mod):
    b=[]
    for c in reversed(a):
        b=[((b[i] if i<len(b) else 0)+(b[i-1] if i else c))%mod
           for i in range(len(b)+1)]
    return b


def fractional_actual():
    # #105's primitive singular root, evaluated independently using an
    # Eisenstein power basis at the actual primitive 11^3-th root.
    n,p,r,h,x0,precision=475,11,3,3,3,8
    mod=p**precision
    x=lift_root(x0,n,p,precision)
    q=cyclo_prime_power(p,h)
    a=folded(n,p,r,p**h,mod,x)
    v0=val(sum(a)%mod,p)
    phi=len(q)-1
    b=shifted_poly_at_one(rem(a,q,mod),mod)
    num=min(phi*val(c,p)+i for i,c in enumerate(b))
    assert num < precision*phi
    assert v0==5 and num==4*phi+p**(h-1)
    print(f"actual fractional: n={n}, p={p}, r=h={h}, scalar={v0}, valuation={num}/{phi}")


def square_seed(n,p,zero):
    M=p*p
    e=degree_e(n,p)
    coefficients=[p**(e-val(j,p))*pow(j//p**val(j,p),-1,M) for j in range(1,n+1)]
    m=n//p**e
    H=[pow(j,-1,p) for j in range(1,m+1)]
    if n<=p:
        # Leading band is at exponent r when n<p.
        assert e==0
    q=[1]*n
    # gcd of Q_n and the reduced harmonic factor: Euclidean over F_p.
    def trim(a):
        while a and a[-1]%p==0:a.pop()
        return a
    a,b=q,trim(H)
    while b:
        b=[c*pow(b[-1],-1,p)%p for c in b]
        a,b=b,trim(rem(a,b,p))
    assert a==[(-zero)%p,1]
    x=lift_root(zero,n,p,2)
    T=sum(c*pow(x,j,M) for j,c in enumerate(coefficients,1))%M
    assert val(T,p)==1
    assert sum(coefficients)%p
    k=next(k for k in range(1,1000) if (n*p**(2*k))//2**((n*p**(2*k)).bit_length()-3)==6)
    print(f"square singular seed n={n}, p={p}: B(xi)/p={T//p}, first hard k={k}")


def main():
    split_case(3,7,1,1,2,1)
    split_case(3,7,2,1,2,1)
    split_case(3,7,2,2,2,1)
    quadratic_case(1,1)
    quadratic_case(2,1)
    split_case(29,59,1,1,48,3)
    split_case(29,59,2,1,48,3)
    fractional_actual()
    square_seed(9,37,26)
    square_seed(25,11,9)
    print("PASS seven exact orbit determinant pairs; two singular square seeds")

if __name__=="__main__":
    main()
