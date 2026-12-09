#!/usr/bin/env python3
"""Exact first-two-digit controls for ramified lift fibres in the 11-adic fifth band."""
from math import isqrt
from check_eleven_fifth_singular import (
    P, P2, euler, cube_pow, norm_pair, expanded_prefix, complementary_resultant,
    NONSQUARE_CUBE_DIGITS, CUBE_NORM, LINEAR,
)


def split_off(n):
    a = 0
    while n % P == 0:
        a += 1
        n //= P
    return a, n


def full_reduced_fiber(e, n, a, cube):
    """Reduce the complete polynomial in X^P^a modulo 121 on one fibre.

    The result is constant for a split fibre and linear in a primitive
    cube root for a cube fibre. Use the exact original coefficient index,
    not the e/e-1 prefix formula or a sparse generator.
    """
    pa = P**a
    result = [pow(P, e, P2), 0]
    for j in range(1, n + 1):
        v, den = split_off(j)
        c = pow(P, e - v, P2) * pow(den, -1, P2) % P2
        if not c:
            continue
        assert j % pa == 0
        h = j // pa
        z0, z1 = cube_pow(h) if cube else (pow(81, h, P2), 0)
        result[0] = (result[0] + z0*c) % P2
        result[1] = (result[1] + z1*c) % P2
    assert all(x % P == 0 for x in result)
    return tuple(x//P for x in result)


def ramified_fifth(e, s, full=False):
    n = s*s
    q = P**e
    assert s%2 == 1 and n//q == 5 and s%P == 0
    a, r = split_off(n)
    assert a%2 == 0 and 2 <= a < e and isqrt(r)**2 == r
    b = n//(q//P)-55
    lin = (s%5 == 0)
    cube = (s%3 == 0)
    comp = complementary_resultant(r)
    assert euler(comp) == (-1 if lin else 1)
    L = expanded_prefix(e, b, False)[0] if lin else 1
    N = norm_pair(expanded_prefix(e, b, True)) if cube else 1
    assert not lin or L == LINEAR[0][b]
    assert not cube or N == CUBE_NORM[0][b]
    # The map z -> z^P^a permutes tame roots. Here P^a is 1 mod 3 and 5
    # because a is even; compare the complete polynomial on the same roots.
    if full and lin:
        assert full_reduced_fiber(e,n,a,False) == (L,0)
    if full and cube:
        assert norm_pair(full_reduced_fiber(e,n,a,True)) == N
    v = a + P**a*(int(lin)+2*int(cube)) - e*(n-1)
    chi = euler(comp*L*N)
    assert (v%2 != 0 or chi == -1) == (lin or (cube and b in NONSQUARE_CUBE_DIGITS))
    return a, b, v + e*(n-1), chi


def sample_cells():
    covered = set()
    for e in range(4,61):
        q = P**e
        for a in range(2,e,2):
            step = P**(a//2)
            for b in range(11):
                low = isqrt((55+b)*(q//P)-1)+1
                high = isqrt((56+b)*(q//P)-1)
                start = ((low+step-1)//step)|1
                cells = set()
                for t in range(start,min(high//step + 1,start+334),2):
                    if t%P == 0:
                        continue
                    cell = (t%3 == 0, t%5 == 0)
                    if cell not in cells:
                        actual_a, actual_b, _, _ = ramified_fifth(e,t*step)
                        assert (actual_a, actual_b) == (a,b)
                        cells.add(cell)
                        covered.add((e,a,b,cell))
    return len(covered)


if __name__ == '__main__':
    print('exact complementary finite-field determinants', sample_cells())
    for e,s in [(4,275),(5,935),(5,957)]:
        a,b,v,c=ramified_fifth(e,s,full=True)
        print('full coefficients',e,s,s*s,a,b,v,c)
    for s in (10043,10065,10087,10131,10175,10285,10527):
        n=s*s
        assert 6*2**26<=4*n<7*2**26
        print('hard degree',s,n,*ramified_fifth(7,s))
