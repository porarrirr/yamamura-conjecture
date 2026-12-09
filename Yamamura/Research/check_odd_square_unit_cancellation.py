#!/usr/bin/env python3
"""Independent multiplication-matrix check for the ramified sixth-band degree."""
p = 11
H = [6, 3, 2, 7, 10]  # monic X^5; ascending remainder coefficients


def mul(a, b):
    z = [0]*9
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i+j] = (z[i+j] + x*y) % p
    for i in range(8,4,-1):
        for j,c in enumerate(H):
            z[i-5+j] = (z[i-5+j] - z[i]*c) % p
    return tuple(z[:5])


def geom(n):
    one = (1,0,0,0,0)
    x = (0,1,0,0,0)
    power, sm = one, (0,)*5
    add = lambda a,b: tuple((u+v)%p for u,v in zip(a,b))
    for bit in bin(n)[2:]:
        sm = add(sm,mul(power,sm))
        power = mul(power,power)
        if bit == '1':
            sm = add(sm,power)
            power = mul(power,x)
    return sm


def norm(f):
    A = [list(mul(f,tuple(int(i==j) for i in range(5)))) for j in range(5)]
    ans = 1
    for i in range(5):
        k = next((j for j in range(i,5) if A[j][i]),None)
        if k is None:
            return 0
        if k != i:
            A[i],A[k] = A[k],A[i]
            ans = -ans
        a = A[i][i]
        ans = ans*a % p
        for j in range(i+1,5):
            c = A[j][i]*pow(a,-1,p) % p
            A[j] = [(u-c*v)%p for u,v in zip(A[j],A[i])]
    return ans


s, e, k = 15480773, 13, 47
n = s*s
assert s%2 == 1 and s%11 == 0 and s%(11**2) != 0
assert n//(11**e) == 6 and 6*2**k <= 4*n < 7*2**k
u, t = norm(geom(n)), norm(geom((s//11)**2))
assert u == t and pow(u,5,p) == p-1
assert (n*u)%p == 0
assert norm(geom(80525)) == 0
assert norm(geom(1)) == 1
print('degree', n, 'new residue', u, 'old prefactor residue', (n*u)%p)
