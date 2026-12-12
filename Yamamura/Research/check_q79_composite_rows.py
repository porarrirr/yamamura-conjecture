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

