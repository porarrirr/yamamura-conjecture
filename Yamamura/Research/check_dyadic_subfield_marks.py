"""Exact dyadic CM norm words and marked odd-order support below degree."""
from math import gcd
from time import monotonic

from flint import nmod_poly
from sympy import isprime, primitive_root, primerange


def quartile3(n):
    scale = 1 << (n.bit_length()-1)
    return 3*scale <= 2*n and 4*n < 7*scale


def phi(q, d, mod):
    return nmod_poly([int(i % (d//q) == 0) for i in range(d-d//q+1)],mod)


def dyadic_cosets(q, r):
    g = int(primitive_root(q))
    k = 1 << r
    logs = {pow(g,i,q):i%k for i in range(q-1)}
    number = gcd(logs[2],k)
    x = nmod_poly([0,1],2)
    f = sorted(phi(q,q,2).factor()[1], key=lambda t: tuple(map(int,t[0])))[0][0]
    current, buckets = nmod_poly([1],2), [nmod_poly([],2) for _ in range(number)]
    for i in range(1,q):
        current = (current*x)%f
        buckets[logs[i]%number] += current
    assert all(int(a.degree()) <= 0 for a in buckets)
    values = [int(a[0]) if a else 0 for a in buckets]
    assert sum(values)%2 == 1
    delta = [values[i]^values[(i+logs[3])%number] for i in range(number)]
    assert bool(sum(delta)) == bool(logs[3]%number)
    return logs[2], logs[3], number, values, delta


def prime_power_word(q, j, r, offset):
    """Upper conductor uses binary cyclic product; small lower direct panel."""
    d, k = q**j, 1 << r
    x = nmod_poly([0,1],8)
    cyc, ph = x**d-1, phi(q,d,8)
    g = int(primitive_root(d))
    step = pow(g,k,d)
    m = (d-d//q)//k

    def move(f,e):
        c = [0]*d
        for i,a in enumerate(f):
            c[e*i%d] = int(a)
        return nmod_poly(c,8)

    seed = nmod_poly([0],8)
    for t,c in enumerate((0,4,2,4,1,4,6)):
        seed += c*x**(offset*t%d)
    out, block, span, used, remaining = nmod_poly([1],8), seed, 1, 0, m
    while remaining:
        if remaining%2:
            out = out*move(block,pow(step,used,d))%cyc
            used += span
        remaining //= 2
        if remaining:
            block = block*move(block,pow(step,span,d))%cyc
            span *= 2
    expected = nmod_poly([1],8)
    if j == 1:
        coeff = [0]*d
        for i in range(m):
            h = pow(step,i,d)
            for t in (3,4):
                e = offset*t*h%d
                coeff[e] = (coeff[e]+4)%8
        expected += nmod_poly(coeff,8)
    if j == 1:
        literal = nmod_poly([1],8)
        for i in range(m):
            literal = literal*move(seed,pow(step,i,d))%ph
        assert literal == out%ph
    assert out%ph == expected%ph


def odd_order_below(q, n):
    odd = (q-1)//((q-1)&-(q-1))
    found, checked = [], 0
    for p in primerange(3,n+1):
        if pow(p,odd,q) != 1:
            continue
        checked += 1
        power = p
        while power*p <= n:
            power *= p
        b = n//power
        if b == 1:
            continue
        h = nmod_poly([pow(j,-1,p) for j in range(1,b+1)],p)
        x = nmod_poly([0,1],p)
        singular = h.gcd(x.pow_mod(n,h)-1)
        size = singular.degree()-int(h(1)==0)
        if size:
            found.append((p,b,size))
    return checked, found


def main():
    start = monotonic()
    for q,r, expected in [
          (17,2,2),(41,2,2),(73,2,2),(337,2,2),
          (1777,2,2),(2593,3,2),(2593,2,0),(337,1,0)]:
        assert isprime(q) and (q-1) % (2 << r) == 0
        n = q*q
        s, t, d, a, delta = dyadic_cosets(q,r)
        # Active dyadic bits are read independently from the actual word
        # at level one and the complete fibre sum at the higher levels.
        assert sum(delta)==expected,(q,r,s,t,d,a,delta)
        offset = (1 << (n.bit_length()-3)) % q
        prime_power_word(q,1,r,offset)
        if q in (17,41,73,337) and r>=2:
            prime_power_word(q,2,r,1 << (n.bit_length()-3))
        print("dyadic", q,r,"actual" if quartile3(n) else "six-slot control",
              (s,t,d,a,delta),flush=True)
    for q, expected in [(337,(673,[(6067,18,1)])),
                        (1777,(14338,[])), (2593,(14286,[]))]:
        assert quartile3(q*q)
        actual = odd_order_below(q,q*q)
        assert actual == expected
        print("below-degree",q,actual,flush=True)
    print(f"exact FLINT checks PASS, {monotonic()-start:.2f}s")


if __name__ == "__main__":
    main()
