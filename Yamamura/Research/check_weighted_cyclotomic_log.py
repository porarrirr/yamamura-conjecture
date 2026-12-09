from itertools import product


def prime_divisors(n):
    out = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


class Ring:
    # Unramified quotient by X^f + sum(g[i]*X^i), with g irreducible mod p.
    def __init__(self, p, g, h):
        self.p, self.g, self.f, self.h = p, g, len(g), h
        self.M = p**(h+1)
        self.P = p**self.f
        self.zero = self.c(0)
        self.one = self.c(1)

    def c(self, a):
        return (a % self.M,) + (0,)*(self.f-1)

    def add(self, a, b):
        return tuple((x+y) % self.M for x,y in zip(a,b))

    def scale(self, a, s):
        return tuple(x*s % self.M for x in a)

    def sub(self, a, b):
        return self.add(a, self.scale(b,-1))

    def mul(self, a, b):
        c = [0]*(2*self.f-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        for i in range(len(c)-1,self.f-1,-1):
            for j,x in enumerate(self.g):
                c[i-self.f+j] -= c[i]*x
        return tuple(x % self.M for x in c[:self.f])

    def pow(self, a, k):
        b = self.one
        while k:
            if k & 1:
                b = self.mul(a,b)
            a = self.mul(a,a)
            k >>= 1
        return b

    def inv(self,a):
        assert any(x % self.p for x in a)
        b = self.pow(a,(self.P-1)*self.p**self.h-1)
        assert self.mul(a,b) == self.one
        return b

    def eq(self,a,b,h):
        return all((x-y) % self.p**h == 0 for x,y in zip(a,b))

    def generator(self):
        for a in product(range(self.p),repeat=self.f):
            if not any(a):
                continue
            if all(not self.eq(self.pow(a,(self.P-1)//r),self.one,1)
                   for r in prime_divisors(self.P-1)):
                t = self.pow(a,self.P**(self.h+1))
                assert self.pow(t,self.P-1) == self.one
                return t
        raise AssertionError('no generator')

    def log_kernel(self,w):
        a = self.sub(self.one,w)
        ratio = self.mul(self.sub(self.one,self.pow(w,self.p)),
                         self.inv(self.pow(a,self.p)))
        delta = self.sub(ratio,self.one)
        assert all(x % self.p == 0 for x in delta)
        y = tuple(x//self.p for x in delta)
        ans = self.zero
        # For j >= 2h+2, j-1-v_p(j) >= h (p odd).
        for j in range(1,2*self.h+2):
            u,e = j,0
            while u % self.p == 0:
                u //= self.p
                e += 1
            coeff = (-1)**(j+1)*self.p**(j-1-e)*pow(u,-1,self.M)
            ans = self.add(ans,self.scale(self.pow(y,j),coeff))
        return ans

    def harmonic(self,z,n):
        ans = self.one
        for i in range(1,n+1):
            ans = self.add(ans,self.scale(self.pow(z,i),pow(i,-1,self.M)))
        return ans


def test_distribution(p,g,n,h):
    R = Ring(p,g,h)
    assert p > n and h <= R.f and (R.P-1) % n == 0
    gen = R.generator()
    k = (R.P-1)//n
    zgen = R.pow(gen,k)
    weighted = [R.zero for _ in range(n)]
    unweighted = [R.zero for _ in range(n)]
    w = R.one
    for i in range(R.P-1):
        if i % n:
            l = R.log_kernel(w)
            a = i % n
            weighted[a] = R.add(weighted[a],R.mul(R.sub(R.one,w),l))
            unweighted[a] = R.add(unweighted[a],l)
        w = R.mul(w,gen)
    for a in range(1,n):
        z = R.pow(zgen,a)
        assert R.eq(R.add(R.one,weighted[a]),R.harmonic(z,n),h)
        assert R.eq(unweighted[a],R.log_kernel(z),h)
        assert R.eq(R.log_kernel(z),R.log_kernel(R.inv(z)),h)
    print('distribution',p,R.f,n,h,'roots',n-1)


def inverse_obstruction(p, d, n):
    R = Ring(p,[0],3)
    gen = R.generator()
    zgen = R.pow(gen,(p-1)//d)
    rows = []
    for i in range(1,d):
        z = R.pow(zgen,i)
        a = R.harmonic(z,n)[0]
        v = 0
        while v < 4 and a % p**(v+1) == 0:
            v += 1
        assert R.eq(R.log_kernel(z),R.log_kernel(R.inv(z)),3)
        rows.append((z[0] % p,v))
    rows.sort()
    print('actual inverse obstruction',p,n,d,rows)
    return rows


if __name__ == '__main__':
    # X^2-3 over F_17; X^3-2 over F_13; irreducible by nonsquare/noncube.
    test_distribution(101,[0],25,1)
    test_distribution(751,[0],25,1)
    test_distribution(17,[-3,0],9,2)
    test_distribution(13,[-2,0,0],9,3)
    assert inverse_obstruction(31,5,25) == [(2,1),(4,1),(8,0),(16,0)]
    assert inverse_obstruction(751,5,25) == [(80,1),(392,0),(460,0),(569,0)]
    print('PASS')
