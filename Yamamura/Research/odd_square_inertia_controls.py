from math import isqrt


def primes_up_to(n):
    sieve = bytearray(b'\1') * (n + 1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p:n+1:p] = b'\0' * ((n-p*p)//p+1)
    return [p for p in range(2, n + 1) if sieve[p]]


def scaled_value(n, p, a):
    assert p*p > n
    mod = p*p
    z, value = 1, p
    for j in range(1, n + 1):
        z = z*a % mod
        coefficient = pow(j//p, -1, mod) if j % p == 0 else p*pow(j, -1, mod)
        value = (value + coefficient*z) % mod
    return value


def order(a, mod):
    t, k = a % mod, 1
    while t != 1:
        t = t*a % mod
        k += 1
        assert k < mod
    return k


ps = primes_up_to(151**2//2)
hits = []
for s in range(3, 152, 2):
    n = s*s
    if n // (1 << (n.bit_length()-3)) != 6:
        continue
    for p in ps:
        if not n < 3*p or not 2*p < n or p*p <= n or p < 5:
            continue
        if pow(-2, n, p) == 1:
            value = scaled_value(n, p, -2)
            assert value % p == 0
            hits.append((n, p, value//p))
assert hits == [(25, 11, 5), (6889, 2657, 224)], hits
n, p = 49, 19
cs = []
for a in [0, -2]:
    g = sum(pow(a, j, p) for j in range(n)) % p
    cs.append((-g*pow((1+a)%p, -p, p)) % p)
assert cs == [18, 14]
assert [order(c, p) for c in cs] == [2, 18]
assert pow(9, 11, 19) == 5 == -2*pow(49, -1, 19)%19
assert order(19, 11) == 10
print('band-2 singular controls:', hits)
print('n=49, p=19: affine multipliers', cs, 'orders 2,18; reciprocal cycles 1,10')
