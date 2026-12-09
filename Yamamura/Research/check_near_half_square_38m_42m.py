import sympy as S

for lo, hi, extrema in [
    (38000003, 40000001, [39339769, 39214235]),
    (40000003, 42000001, [40108559, 40448535]),
]:
    roots = [lo, hi] + extrema + [lo + 2*((7919*i)%1000000) for i in range(1,101)]
    for s in roots:
        n = s*s
        p = int(S.prevprime((n+1)//2))
        trials = 0
        while 3*p > n:
            trials += 1
            z = 3*(pow(2,n,p)+1)%p
            if S.legendre_symbol(z,p) == -1:
                if s in roots[:4]:
                    print(s,n,p,n-2*p,trials,z)
                break
            p = int(S.prevprime(p))
        else:
            raise AssertionError(s)
    print("independent direct exponent and prevprime controls:",len(roots))
