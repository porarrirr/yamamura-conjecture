from math import gcd, isqrt, lcm


def prime_trial(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n)+1))


def mul(a, b, h, p):
    d = len(h)-1
    c = [0]*(2*d-1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            c[i+j] = (c[i+j]+u*v)%p
    for i in range(len(c)-1,d-1,-1):
        for j in range(d):
            c[i-d+j] = (c[i-d+j]-c[i]*h[j])%p
    return c[:d]


def xvec(h,p):
    d=len(h)-1
    return [(-h[0])%p] if d==1 else [0,1]+[0]*(d-2)


def geom(n,h,p):
    d=len(h)-1
    one=[1]+[0]*(d-1)
    def combine(pair, other):
        a,b=pair; c,e=other
        return mul(a,c,h,p),[(u+v)%p for u,v in zip(b,mul(a,e,h,p))]
    acc=(one,[0]*d); cur=(xvec(h,p),one)
    while n:
        if n&1: acc=combine(acc,cur)
        cur=combine(cur,cur); n//=2
    return acc


def monic_h(p,m):
    return [m*pow(j,-1,p)%p for j in range(1,m+1)]


def band(n,p):
    Q=1
    while Q*p<=n: Q*=p
    assert Q>1
    return n//Q


def hard(n):
    Q=1<<(n.bit_length()-1)
    return 6*Q<=4*n<7*Q


def check(S,M,q,K,steps):
    assert q>max(S) and pow(q,2*K,M)==1
    bands=controls=escapes=0
    for p in S:
        assert prime_trial(p) and M%p==0
        for m in range(2,p):
            h=monic_h(p,m); one=[1]+[0]*(m-2)
            power,gs=geom(M,h,p)
            assert power==one and gs==[0]*(m-1)
            bands+=1
    for t in range(1,steps+1):
        # The direct integer n is intentionally limited to manageable exponent steps.
        n=q**(2*K*t)
        for p in S:
            m=band(n,p)
            if m>1:
                h=monic_h(p,m); one=[1]+[0]*(m-2)
                assert geom(n,h,p)[1]==one
            controls+=1
        escapes+=hard(n)
    print(f'S={S}, M={M}, q={q}, K={K}: {bands} complete-band period checks, {controls} degree-local controls, {escapes}/{steps} dyadic escapes')
    return bands,controls,escapes


def main():
    q=22518007329831551
    fac={2:1,5:2,19:1,37:1,43:1,353:1,3221:1,13103:1}
    from math import prod
    assert prod(p**a for p,a in fac.items())==q-1
    assert all(prime_trial(p) for p in fac)
    assert pow(13,q-1,q)==1 and all(gcd(pow(13,(q-1)//p,q)-1,q)==1 for p in fac)
    assert prime_trial(449) and prime_trial(23)
    assert hard(q*q) and hard(449*449)
    check((3,5,7),16800,449,1,100)
    check((3,5,7),16800,23,30,100)
    check((3,5,7,11),2446346921507042400,q,1,100)
    # Check a single universal exponent-step congruence without constructing enormous n.
    M=2446346921507042400
    assert pow(23,2*31269420,M)==1
    assert pow(23,2*188370,M)==1
    print('large-step modular checks passed')


if __name__=='__main__': main()
