"""Independent exact checks of selected direct-sieve witnesses."""
import sympy as S

x = S.Symbol("x")
for s, p, expected in [
    (34047551,149,128), (34532091,173,68), (35939051,149,70),
    (34225815,157,50), (35055309,127,6), (36700119,163,101),
    (37693335,113,47),
]:
    n = s*s
    q, d = 1, n
    while q*p <= n:
        q *= p
    while d % p == 0:
        d //= p
    m = n//q
    H = S.Poly(sum(pow(j,-1,p)*x**j for j in range(1,m+1))+int(q==1),x,modulus=p)
    assert d==n or H.eval(1)%p
    L = S.Poly(x-1,x,modulus=p)
    J = H*L
    u, v, k = S.Poly(1,x,modulus=p), S.Poly(x,x,modulus=p).rem(J), d
    while k:
        if k&1:
            u = (u*v).rem(J)
        v = (v*v).rem(J)
        k //= 2
    B = (u-S.Poly(1,x,modulus=p)).exquo(L)
    assert not B.is_zero
    r = int(H.resultant(B))*pow(int(H.LC())%p,d-1-B.degree(),p)%p
    assert r==expected and pow(r,(p-1)//2,p)==p-1
    print(s,n,p,m,r)
