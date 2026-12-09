"""Exact modular-resultant controls for growing-precision norm escape.
No claim to verify the analytic prime-in-interval theorem or the full proof.
The large-degree controls use the monic truncated-harmonic case only.
"""
from math import lcm, isqrt
from itertools import product
import sympy as sp


def hard(n):
    Q = 1 << (n.bit_length() - 1)
    return 6 * Q <= 4*n < 7*Q


def prime_trial(n):
    return n >= 2 and (n == 2 or n % 2 == 1 and all(n % i for i in range(3, isqrt(n)+1, 2)))


def period(p, a):
    return p**(3*a) * lcm(*(p**j-1 for j in range(1,p-1)))


def trunc(n,p,a):
    e=0; pe=1
    while pe*p<=n:
        pe*=p; e+=1
    assert e>=a
    return n//(pe//p**(a-1))


def model(p,a,m):
    P=p**a; b=[0]
    for j in range(1,m+1):
        v=0; j0=j
        while j0%p==0:
            j0//=p; v+=1
        b.append(p**(a-1-v)*pow(j0,-1,P)%P)
    assert b[-1]%p
    inv=pow(b[-1],-1,P)
    return [v*inv%P for v in b]


class Ring:
    def __init__(self,p,a,f):
        self.p=p; self.P=p**a; self.f=f; self.d=len(f)-1
        self.one=[1]+[0]*(self.d-1)
        self.zero=[0]*self.d
        self.x=self.mul_raw([0,1])

    def mul_raw(self,c):
        c=[x%self.P for x in c]+[0]*max(0,self.d-len(c))
        for i in range(len(c)-1,self.d-1,-1):
            v=c[i]
            if v:
                for j in range(self.d):
                    c[i-self.d+j]=(c[i-self.d+j]-v*self.f[j])%self.P
        return c[:self.d]

    def mul(self,a,b):
        c=[0]*(2*self.d-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    c[i+j]+=x*y
        return self.mul_raw(c)

    def add(self,a,b):
        return [(x+y)%self.P for x,y in zip(a,b)]

    def geom(self,b,n):
        a,s=self.one,self.zero; t=self.one
        while n:
            if n&1:
                s,a=self.add(s,self.mul(a,t)),self.mul(a,b)
            t,b=self.add(t,self.mul(b,t)),self.mul(b,b)
            n//=2
        return s,a

    def power(self,b,n):
        return self.geom(b,n)[1]

    def norm(self,b):
        cols=[]; x=b
        for _ in range(self.d):
            cols.append(x);x=self.mul(x,self.x)
        A=[list(row) for row in zip(*cols)]; D=1
        for i in range(self.d):
            j=next(j for j in range(i,self.d) if A[j][i]%self.p)
            if i!=j:
                A[i],A[j]=A[j],A[i];D=-D
            u=A[i][i];D=D*u%self.P;inv=pow(u,-1,self.P)
            for j in range(i+1,self.d):
                v=A[j][i]*inv%self.P
                for k in range(i+1,self.d):
                    A[j][k]=(A[j][k]-v*A[i][k])%self.P
                A[j][i]=0
        return D%self.P

    def prime_power_norm(self,q,b):
        return self.norm(self.geom(self.power(self.x,q**(b-1)),q)[0])

    def mixed_norm(self,q,b,r,c):
        num=self.norm(self.geom(self.power(self.x,q**b*r**(c-1)),r)[0])
        den=self.norm(self.geom(self.power(self.x,q**(b-1)*r**(c-1)),r)[0])
        return num*pow(den,-1,self.P)%self.P


def find_roots(p,a,wanted=2):
    D=period(p,a); found={}
    for k in range(1,2000):
        q=k*D+1;n=q*q
        if q<=a*p**a or not hard(n):continue
        m=trunc(n,p,a)
        if m%p**(a-1) or len(found.get(m,[]))>=wanted:continue
        if sp.isprime(q) and prime_trial(q):
            found.setdefault(m,[]).append(q)
        if len(found.get(p**(a-1),[]))>=wanted and any(len(v)>=wanted for m,v in found.items() if m!=p**(a-1)):
            break
    assert len(found.get(p**(a-1),[]))>=wanted
    return {m:v for m,v in found.items() if len(v)>=wanted}


def main():
    cells=0; mixed=0
    for p,a in [(3,2),(3,3),(5,2)]:
        D=period(p,a)
        for m,qs in find_roots(p,a).items():
            f=model(p,a,m);ring=Ring(p,a,f); P=ring.P
            vals=[]
            for q in qs:
                assert q%D==1 and hard(q*q) and trunc(q*q,p,a)==m and q>a*p**a
                r=ring.prime_power_norm(q,1);s=ring.prime_power_norm(q,2)
                assert r%p==1 and s==1
                assert ring.prime_power_norm(q,3)==1
                if m==p**(a-1):assert r==pow(sum(f)%P,-1,P)
                vals.append(r);cells+=3
            assert len(set(vals))==1
            print('prime-square controls',p,a,m,qs,'R residue',vals[0],'S residue',1)
    p,a=3,2;D=period(p,a)
    qs=[i*D+1 for i in range(1,80) if sp.isprime(i*D+1) and prime_trial(i*D+1)]
    for i,q in enumerate(qs):
        for r in qs[i+1:]:
            n=(q*r)**2
            if not hard(n):continue
            m=trunc(n,p,a)
            if m%p**(a-1):continue
            ring=Ring(p,a,model(p,a,m)); P=ring.P
            Cinv=ring.prime_power_norm(q,1)
            assert Cinv%p==1 and ring.prime_power_norm(r,1)==Cinv
            for b,c in product((1,2),repeat=2):
                expected=pow(Cinv,-1,P) if (b,c)==(1,1) else 1
                assert ring.mixed_norm(q,b,r,c)==expected
                mixed+=1
            assert ring.prime_power_norm(q,2)==ring.prime_power_norm(r,2)==1
            print('mixed control',q,r,n,m,Cinv)
            print('PASS:',cells,'prime-power norm residues;',mixed,'mixed norm residues')
            return
    raise AssertionError('no mixed control')

if __name__=='__main__':main()
