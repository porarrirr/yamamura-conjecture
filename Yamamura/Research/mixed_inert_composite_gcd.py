"""A conservative composite-modulus GCD cut by exact invertible row operations."""
from flint import fmpz, fmpz_mod_poly_ctx, fmpz_mod_ctx


class Nonunit(Exception):
    def __init__(self, value):
        self.value = value


class CompositeCut:
    def __init__(self, n, cutoff=18):
        self.n = fmpz(n)
        assert self.n%2==1 and self.n>1
        # python-flint initializes a probable-prime test for each context.
        # The even lift makes that test immediate; all certificates project to n.
        self.M = fmpz_mod_ctx(2*self.n)
        self.R = fmpz_mod_poly_ctx(self.M)
        one, zero = self.R(1), self.R(0)
        self.identity = (one,zero,zero,one)
        self.cutoff = cutoff
        self.steps = 0

    def apply(self,M,a,b):
        return self.trim(M[0]*a+M[1]*b), self.trim(M[2]*a+M[3]*b)

    @staticmethod
    def product(M,T):
        a,b,c,d = M;e,f,g,h = T
        return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h

    def trim(self,a):
        j=a.degree()
        while j>=0 and int(a[j])%self.n==0:
            j-=1
        return a.truncate(j+1) if j<a.degree() else a

    def lift_inv(self,v):
        c=fmpz(int(v))%self.n
        g=self.n.gcd(c)
        if g!=1:
            raise Nonunit(g)
        if c%2==0:
            c+=self.n
        return self.M(c).inverse()

    def division(self,a,b):
        self.steps += 1
        a,b=self.trim(a),self.trim(b)
        lc=b.leading_coefficient()
        if not lc.is_one():
            u=self.lift_inv(lc)
            if int(lc)%2==0:
                b=b+self.R.gen()**b.degree()*self.M(self.n)
            q,r=divmod(a,b*u)
            return self.trim(q*u),self.trim(r)
        q,r=divmod(a,b)
        return self.trim(q),self.trim(r)

    def halve(self,a,b):
        """Accumulate exact unimodular operations down to half the degree."""
        a,b=self.trim(a),self.trim(b)
        m=(a.degree()+1)//2
        if not b or b.degree()<m:
            return self.identity
        if a.degree()<=self.cutoff:
            M=self.identity
            while b and b.degree()>=m:
                q,r=self.division(a,b)
                M=(M[2],M[3],M[0]-q*M[2],M[1]-q*M[3])
                a,b=b,r
            return M

        M=self.halve(a.right_shift(m),b.right_shift(m))
        c,d=self.apply(M,a,b)
        if not d or d.degree()<m:
            return M
        if c.degree()<=d.degree():
            # The certificate only depends on exact degree-reducing row ops.
            return self.identity
        q,e=self.division(c,d)
        T=(M[2],M[3],M[0]-q*M[2],M[1]-q*M[3])
        if not e or e.degree()<m:
            return T
        k=2*m-d.degree()
        if k<=0 or d.degree()>=a.degree():
            return T
        U=self.halve(d.right_shift(k),e.right_shift(k))
        return self.product(U,T)

    def certify(self,A,B):
        """Return gcd-degree if legal, or raise Nonunit with a conservative support."""
        a,b=self.trim(self.R(A)),self.trim(self.R(B))
        if a.degree()<b.degree():
            a,b=b,a
        while b and b.degree()>0:
            if a.degree()>self.cutoff and b.degree()>=a.degree()//2:
                M=self.halve(a,b)
                c,d=self.apply(M,a,b)
                if d.degree()<b.degree() and c.degree()>=d.degree():
                    a,b=c,d
                    continue
            _,r=self.division(a,b)
            a,b=b,r
        g=b if b else a
        if not g:
            return -1
        h=self.n.gcd(int(g.leading_coefficient()))
        if h!=1:
            raise Nonunit(h)
        return g.degree()


if __name__=='__main__':
    from random import Random
    from flint import nmod_poly
    rng=Random(3249); cases=0; factors=0
    for P in [(3,5),(7,11),(29,31),(491,499)]:
        n=(P[0]*P[1])**2
        for d in [2,5,12,33,77,131]:
            for t in range(30):
                k=CompositeCut(n,cutoff=5)
                a=[rng.randrange(n) for _ in range(d)]+[1]
                b=[rng.randrange(n) for _ in range(d-1)]+[1]
                try:
                    h=k.certify(a,b)
                    for p in P:
                        assert nmod_poly(a,p).gcd(nmod_poly(b,p)).degree()==h
                except Nonunit as e:
                    assert 1<e.value<=n and n%e.value==0
                    factors+=1
                cases+=1
    print('composite unit/gcd/factor controls',cases,factors,flush=True)
