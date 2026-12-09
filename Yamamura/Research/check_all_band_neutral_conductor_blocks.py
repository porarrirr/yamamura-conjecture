import math
import sympy as S

x = S.symbols('x')


def poly(expr, p):
    return S.Poly(expr, x, modulus=p)


def phi(d, p):
    return poly(S.cyclotomic_poly(d, x), p)


def harmonic(m, p):
    return poly(sum(pow(i, -1, p)*x**i for i in range(1,m+1)), p)


def band(n,p):
    e, a = 0, 1
    while a*p <= n:
        a *= p
        e += 1
    return e,n//a,a


def weighted_overlap(P,H):
    K=0
    for f,mult in H.factor_list()[1]:
        T,k=P,0
        while T.rem(f).is_zero:
            T=T.exquo(f)
            k+=1
        K+=f.degree()*mult*k
    return K


def block(d,t,p):
    B=poly(1,p)
    for c in S.divisors(t*t):
        if c>1:
            B*=phi(d*c,p)
    return B


def permutes(H,t,p):
    U=H.exquo(poly(x,p)) if H.eval(0)==0 else H
    while U.degree()>0 and U.eval(0)==0:
        U=U.exquo(poly(x,p))
    if U.degree()==0:
        return True
    # Each factor has degree <= deg U. Coprimality with the orders in
    # the actual factor fields makes the power map injective.
    if any(math.gcd(t,p**f.degree()-1)!=1 for f,k in U.factor_list()[1]):
        return False
    return U.compose(poly(x**(t*t),p).rem(U)).rem(U).is_zero


def check_block(H,d,t,p):
    assert math.gcd(d,t)==1 and t%p and permutes(H,t,p)
    P=phi(d,p)
    B=block(d,t,p)
    assert B*P==P.compose(poly(x**(t*t),p))
    K=weighted_overlap(P,H)
    got=int(B.resultant(H))%p
    want=pow(int(H.LC())%p,B.degree(),p)*pow(t*t,K,p)%p
    assert got==want!=0 and pow(got,(p-1)//2,p)==1, (p,d,t,got,want)
    return K


def direct_actual(N,p):
    L=math.lcm(*range(1,N+1))
    return S.Poly.from_dict({(0,):L%p, **{(i,):(L//i)%p for i in range(1,N+1)}}, x, modulus=p), L


def hard(n):
    a=1<<(n.bit_length()-1)
    return 6*a<=4*n<7*a


def band_two(n,p):
    assert band(n,p)[1]==2 and p%2
    assert n%p
    v=(pow(-2,n,p)-1)*pow(-3,-1,p)%p
    return v,pow(v,(p-1)//2,p)


def main():
    synthetic=0
    positive_overlap=0
    for p,m,t,ds in [(3,2,5,[1,3,9]), (5,3,7,[1,3,9]), (7,4,5,[1,3,7,9]), (11,2,9,[1,5,25])]:
        H=harmonic(m,p)
        for d in ds:
            K=check_block(H,d,t,p)
            synthetic+=1
            positive_overlap+=K>0
    # A genuinely nonidentity permutation (3 <-> 4 mod 11), repeated
    # roots in H, and a repeated cyclotomic factor when d=55.
    p=11;t=3;H=poly((x-3)**2*(x-4)**2,p)
    assert pow(3,t*t,p)==4 and pow(4,t*t,p)==3
    for d in [1,5,55]:
        K=check_block(H,d,t,p)
        synthetic+=1;positive_overlap+=K>0
        if d==55: assert K==40
    actual=0
    for n0,t,p in [(9,5,3),(9,7,5),(9,5,7),(25,3,5)]:
        N=n0*t*t;e,m,a=band(N,p)
        H=harmonic(m,p)
        assert e>=1 and permutes(H,t,p)
        A,L=direct_actual(N,p)
        for d in S.divisors(n0):
            B=block(d,t,p);K=weighted_overlap(phi(d,p),H)
            got=int(B.resultant(A))%p
            want=pow((L//a)*pow(m,-1,p)%p,B.degree(),p)*pow(t*t,K,p)%p
            assert got==want!=0 and pow(got,(p-1)//2,p)==1
            actual+=1
    # Exact same-band sign preservation and a nonneutral sign reversal.
    n=57**2;p=11
    for t,sign in [(131,p-1),(127,1)]:
        N=n*t*t
        assert S.isprime(t) and math.gcd(n,t)==1 and hard(n) and hard(N)
        assert band_two(n,p)[1]==p-1 and band_two(N,p)[1]==sign
        print(f'n={n}, t={t}, N={N}, p={p}, residue/sign={band_two(N,p)}')
    print(f'PASS: {synthetic} polynomial block checks ({positive_overlap} singular), {actual} direct actual mixed block checks, 2 hard-quarter sign controls')

if __name__=='__main__':
    main()
