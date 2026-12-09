from math import comb


def vp(x, p):
    if x == 0:
        return 10**9
    a = 0
    while x % p == 0:
        a += 1
        x //= p
    return a


def check(p, s, h, z0):
    n = s*s
    a = vp(n,p)
    e = 0
    while p**(e+1) <= n:
        e += 1
    assert 1 <= h <= a
    r = n//p**a
    assert pow(z0,r,p) == 1
    T = e+a-2*h+(1 if z0 == 1 else 2)
    K = T+3
    mod = p**K
    z = pow(z0,p**K,mod)
    P = p**h
    step = P//p
    phi = P-step
    c = [0]*phi
    for j in range(1,n+1):
        k = vp(j,p)
        if k >= h:
            continue
        w = p**(e-k)*pow(j//p**k,-1,mod)*pow(z,j,mod)%mod
        b = j%P
        c[0] = (c[0]-w)%mod
        if b < phi:
            c[b] = (c[b]+w)%mod
        else:
            for t in range(p-1):
                i = b-phi+t*step
                c[i] = (c[i]-w)%mod
    # x=1+pi, Phi_{p^h}(1+pi) Eisenstein.
    d = [sum(c[i]*comb(i,j) for i in range(j,phi))%mod for j in range(phi)]
    val = min(phi*vp(v,p)+j for j,v in enumerate(d))
    # p^T * (x^(p^(h-1))-1) has uniformizer value phi*T+step.
    lower = phi*T+step
    assert val >= lower, (p,s,h,z0,val,lower)
    if z0 == 1:
        unit = -r%p
    else:
        eta = pow(z0,p**(h-1),p)
        q = pow(eta,p,p)
        H = sum(pow(eta,j,p)*pow(j,-1,p) for j in range(1,p))%p
        unit = -r*pow(q-1,-1,p)*H%p
    # At pi_h^step, the leading coefficient of x^step-1 is one;
    # p^T remains factored rather than replaced by a uniformizer.
    assert (d[step]//p**T)%p == unit, (p,s,h,z0,unit,d[step])
    if unit:
        assert val == lower
    return bool(unit)


if __name__ == '__main__':
    total = exact = 0
    for p,s in [(3,3),(3,9),(3,15),(5,5),(5,15),(5,25),(7,7),(7,21),(11,33),(11,55),(13,39),(19,57)]:
        a=vp(s*s,p)
        r=s*s//p**a
        for h in range(1,min(a,2)+1):
            for z in range(1,p):
                if pow(z,r,p)==1:
                    exact += check(p,s,h,z)
                    total += 1
    print(f'{total} actual scaled critical-value differences; {exact} exact leading valuations; PASS')
