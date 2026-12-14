"""Exact integer controls for harmonic-shallow-pair-bound.md. Standard library."""
from decimal import Decimal, localcontext
from itertools import combinations
from math import isqrt, lcm, prod
from platform import python_version


def prime(p):
    if p == 1+49*355*2**1280:
        # Every prime divisor then exceeds 2^1280 > sqrt(p).
        return pow(3, (p-1)//2, p) == p-1
    return p > 1 and all(p % i for i in range(2, isqrt(p) + 1))


def reduce_upper(f, q):
    n = q*q
    d = n-q
    v = [0]*n
    for i, c in enumerate(f):
        v[i % n] += c
    return [v[i]-v[d+i % q] for i in range(d)]


def multiply(f, g, q):
    v = [0]*(len(f)+len(g)-1)
    for i, c in enumerate(f):
        for j, b in enumerate(g):
            v[i+j] += c*b
    return reduce_upper(v, q)


def value(f, z, p):
    v = 0
    for c in reversed(f):
        v = (v*z+c) % p
    return v


def harmonic(q):
    n = q*q
    L = lcm(*range(1, n+1))
    a = [L]+[L//j for j in range(1, n+1)]
    assert all(j*a[j] == L for j in range(1, n+1))
    return a


def sparse(q):
    n = q*q
    L = lcm(*range(1, n+1))
    f = [0]*n
    f[0] = L//n + L
    for j in range(1, q):
        f[q*j] = (L//q)*pow(j, -1, n)
    M = q**3
    r = [c % M for c in reduce_upper(f, q)]
    for ell in range(q+1, n+1):
        if not prime(ell):
            continue
        f = [0]*(n+1)
        for i in range(1, n//ell+1):
            f[i*ell] = (L//ell)*pow(i, -1, ell)
        v = reduce_upper(f, q)
        r = [c+M*((t-c)*pow(M, -1, ell) % ell) for c, t in zip(r, v)]
        M *= ell
    assert r == [c % M for c in reduce_upper(harmonic(q), q)]
    return M, r


def packets(q, giant):
    n = q*q
    pairs = [(68611537, 43652623, 6542922)] if q == 3 else []
    if giant:
        assert q == 7
        p = 1+49*355*2**1280
        y = next(pow(i, (p-1)//n, p) for i in range(2, p)
                 if pow(i, (p-1)//q, p) != 1)
        return [(p, y, pow(y, 2, p))]
    p = n**3+1
    while len(pairs) < {3: 2, 5: 17, 7: 75}[q]:
        while not prime(p):
            p += n
        y = next(pow(i, (p-1)//n, p) for i in range(2, p)
                 if pow(i, (p-1)//q, p) != 1)
        z = pow(y, q+1 if len(pairs) % 2 == 0 else 2, p)
        pairs.append((p, y, z))
        p += n
    return pairs


def fixed_vector(q, pairs, c0, c1):
    # h/m has denominators only at the two chosen places per prime.
    n, d = q*q, q*q-q
    m = 1
    h = [0]*d
    for p, y, z in pairs:
        assert prime(p) and p > n**3 and p % n == 1 and m % p
        assert y != z and y*z % p != 1
        assert all(pow(t, n, p) == 1 and pow(t, q, p) != 1 for t in (y, z))
        a, b = [[pow(t, -i, p)-pow(t, -d-i % q, p)
                 for i in range(d)] for t in (y, z)]
        inv = pow(a[0]*b[1]-a[1]*b[0], -1, p)
        u = (c0*b[1]-c1*b[0])*inv % p
        v = (a[0]*c1-a[1]*c0)*inv % p
        h = [c+m*((u*x+v*w-c)*pow(m, -1, p) % p)
             for c, x, w in zip(h, a, b)]
        m *= p
    h = [(c+m//2) % m-m//2 for c in h]
    assert h[:2] == [c0, c1] and any(c % q for c in h)
    assert sum(map(abs, h))**d <= (2*d)**d*m**(d-2)
    for p, y, z in pairs:
        assert all(not value(h, x, p) for i in range(1, n) if i % q
                   if (x := pow(y, i, p)) not in (y, z))
    return m, h


def distance(h, m, r, M, q):
    v = [c*pow(m, -1, M) % M for c in multiply(h, r, q)]
    return max(min(c, M-c) for c in v)


def check_packet(q, c0, c1, giant=False):
    a = harmonic(q)
    L = a[0]
    M, r = sparse(q)
    pairs = packets(q, giant)
    m, h = fixed_vector(q, pairs, c0, c1)
    d = q*q-q
    assert m*m <= sum(a)**d
    bound = (L+a[-1])*sum(map(abs, h))
    assert 2*q*bound < m*M
    same = 0
    for p, y, z in pairs:
        same += pow(y, q, p) == pow(z, q, p)
        if p == 68611537:
            assert value(a, y, p) == value(a, z, p) != 0
    if not giant:
        assert 0 < same < len(pairs)
    if q == 7:
        with localcontext() as ctx:
            ctx.prec = 35
            T = 3*d*q
            assert T < Decimal(m).ln() < 2*T
            assert giant or all(Decimal(p).ln() < T for p, _, _ in pairs)
        # Conjugation carries the denominator ideal along with h.
        distances = []
        for u in range(1, q*q):
            if u % q == 0:
                continue
            v = [0]*(q*q)
            for i, c in enumerate(h):
                v[i*u % (q*q)] = c
            v = reduce_upper(v, q)
            assert sum(map(abs, v))**d <= (2*d)**d*m**(d-2)
            assert any(c % q for c in v)
            bnd = (L+a[-1])*sum(map(abs, v))
            D2 = distance(v, m, r, M, q)
            assert 2*q*bnd < m*M and m*D2 > bnd
            distances.append(D2)
        print("conjugates", len(distances), "min D", min(distances))
    D = distance(h, m, r, M, q)
    assert m*D > bound
    # Check the q-adic digit separation independently, including wraparound.
    digits = []
    for t in range(q):
        s = r[:]
        s[0] += (t-1)*L
        digits.append([c*pow(m, -1, M) % M for c in multiply(h, s, q)])
    for x, y in combinations(digits, 2):
        assert max(min((i-j) % M, (j-i) % M) for i, j in zip(x, y)) >= M//q
    print("packet", q, "same/different", same, len(pairs)-same,
          "m bits", m.bit_length(), "D", D, "floor(E)", bound//m)
    if q == 5:
        # An independent integer witness in J, unrelated to the harmonic input.
        w = [14971517, 31267911, -35741555, -20789117, 12509228,
             3696893, 38237266, -15579927, 28100484, 8120410,
             16707330, 41451802, -926286, 70925, 22462627,
             26387060, 40799661, -18248742, 16384098, 4770530]
        assert sum(map(abs, w)) < L
        assert all(not value(w, x, p) for p, y, z in pairs for x in (y, z))
        c = multiply(h, w, q)
        assert not any(x % m for x in c)
        D0 = distance(h, m, w, M, q)
        assert D0*m == max(map(abs, c)) <= bound
        w[0] += L
        D1 = distance(h, m, w, M, q)
        assert D1*m > bound and D0+D1 >= M//q
        print("artificial input, before/after L", D0, D1)


if __name__ == "__main__":
    print(python_version())
    qs = [q for q in range(3, 32) if prime(q)]
    for q0 in qs:
        sparse(q0)
    print("sparse CRT", qs)
    check_packet(3, 1877705, -6810806)
    check_packet(5,
                 -14173841158362536103687951693275532683382060372602464069827224969,
                 -18645148735120872634336382180983171857747690453113008018602246478)
    check_packet(
        7,
        int("-3452667248106500442334267346011115223915472256920830692451353790181947483"
            "22971529846507849251557011921423551738062815171186921346921196989677333418"
            "19531323953726318525620064607231689049908097118756455560155236961957364718"
            "08559441209357453838279141793844256555786448919321898380514939104854004940"
            "08707626293015644847930593413322738153812259040863422906235372887030746"),
        int("37244244396862924468382177941223151133729307600382770642223091721832764860"
            "53701431599005228730037365026363477188807982157741658903136234584878579398"
            "31753871266206639328229011616953879404619820461618086403747695889853716585"
            "72422273536431484674329019392454255408180574489540908539328644287661643993"
            "8562216023063839237827260230769974015294091796601906425890640684233310"))
    check_packet(
        7,
        int("10659538410725345114111967491390115475116982634628522616801738612531430142"
            "57865224426593692095198195358775373080029425938458409309425793629222459205"
            "44155481915532136066175941164468303584909974627155843766509918195665602465"
            "17936213716055364770780879547836085545174049990338358001893835014967234359"
            "22227849971169861576650755610295653526241063289705128385037472558514241607"
            "3"),
        int("25807930797519889115459169269816250695465354771111806417841299996221559810"
            "28524962433557693665585716029288226697099164119885451321196207695927627721"
            "25218471752205466114085043241518022628688990735681151708507997491708059862"
            "67652010922683118706375982790567003458537404614295646357783650316687922399"
            "10778451527281076815898515684022174997944425200079579443777628593413092952"
            "4"),
        giant=True)
