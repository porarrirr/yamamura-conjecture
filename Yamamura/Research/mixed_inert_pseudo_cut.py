"""Exact pseudo-remainder certificates queue all modular unit checks."""
from mixed_inert_composite_gcd import CompositeCut, Nonunit


class PseudoCut(CompositeCut):
    def __init__(self,n,cutoff=16):
        super().__init__(n,cutoff)
        self.z=self.M(1)

    def pdiv(self,a,b):
        c=b.leading_coefficient()
        scale=self.M(1)
        q=self.R(0)
        bc=b.degree()
        while a and a.degree()>=bc:
            delta=a.degree()-bc
            v=a.leading_coefficient()
            a=self.trim(c*a-(b*v).left_shift(delta))
            q=c*q+self.R(v).left_shift(delta)
            scale*=c
            self.z*=c
            self.steps+=1
        return self.trim(q),a,scale

    def h(self,a,b):
        a,b=self.trim(a),self.trim(b)
        m=(a.degree()+1)//2
        if not b or b.degree()<m:
            return self.identity
        if a.degree()<=self.cutoff:
            M=self.identity
            while b and b.degree()>=m:
                q,r,c=self.pdiv(a,b)
                M=(M[2],M[3],c*M[0]-q*M[2],c*M[1]-q*M[3])
                a,b=b,r
            return M
        M=self.h(a.right_shift(m),b.right_shift(m))
        c,d=self.apply(M,a,b)
        if not d or d.degree()<m:
            return M
        if c.degree()<=d.degree():
            return self.identity
        q,e,v=self.pdiv(c,d)
        T=(M[2],M[3],v*M[0]-q*M[2],v*M[1]-q*M[3])
        if not e or e.degree()<m:
            return T
        k=2*m-d.degree()
        if k<=0 or d.degree()>=a.degree():
            return T
        return self.product(self.h(d.right_shift(k),e.right_shift(k)),T)

    def certify(self,A,B):
        a,b=self.trim(self.R(A)),self.trim(self.R(B))
        if a.degree()<b.degree():a,b=b,a
        while b and b.degree()>0:
            if a.degree()>self.cutoff and b.degree()>=a.degree()//2:
                c,d=self.apply(self.h(a,b),a,b)
                if d.degree()<b.degree() and c.degree()>=d.degree():
                    a,b=c,d
                    continue
            _,e,_=self.pdiv(a,b)
            a,b=b,e
        g=b if b else a
        h=self.n.gcd(int(self.z*g.leading_coefficient()))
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
                k=PseudoCut(n,cutoff=5)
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
    print('pseudo composite unit/gcd/factor controls',cases,factors,flush=True)
