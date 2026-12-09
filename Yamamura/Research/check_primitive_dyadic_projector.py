#!/usr/bin/env python3
"""Exact primitive/raised dyadic traces for the actual harmonic norm factors."""
from collections import Counter
from itertools import product
from math import gcd, prod

from flint import nmod_poly
from sympy import Matrix, Poly, Symbol, cyclotomic_poly, divisors, factorint, mobius, primerange, primitive_root, totient
from functools import cache

X=Symbol("X")


class Periods:
    def __init__(self, local, l):
        self.f=prod(q for q,g,e,w in local)
        self.l=l
        self.lab={i:0 for i in range(1,self.f) if gcd(i,self.f)==1}
        for q,g,e,w in local:
            V={pow(g,e*j,q):j for j in range(l)}
            self.lab={i:(z+w*V[pow(i,e,q)])%l for i,z in self.lab.items()}
        self.C=[[x for x in self.lab if self.lab[x]==j] for j in range(l)]
        assert self.lab[2]==0 and self.lab[self.f-1]==0
        assert len({len(v) for v in self.C})==1

    def primitive_rank(self,j=1):
        a=[rem2(bits_cancel((j*i)%self.f for i in c),phi2(self.f))
           for c in self.C]
        return rank(a)

    def model(self,gamma=None):
        l,f=self.l,self.f
        P=Poly(cyclotomic_poly(f,X),X)
        yy=[Poly(sum(X**a for a in c),X)%P for c in self.C]
        c=int(mobius(f))
        assert sum(yy)==c
        basis=[Poly(1,X)]+yy[:-1]
        def vec(a):
            return Matrix([a.nth(j) for j in range(P.degree())])
        V=Matrix.hstack(*[vec(z) for z in basis])
        T={}
        for i,j in product(range(l),repeat=2):
            if (i,j) in T:
                continue
            u=V.gauss_jordan_solve(vec(basis[i]*basis[j]%P))[0]
            assert all(a.q==1 for a in u)
            T[i,j]=T[j,i]=tuple(int(a) for a in u)
        def mat(u):
            return Matrix([[sum(u[i]*T[i,j][k] for i in range(l))
                            for j in range(l)] for k in range(l)])
        assert Matrix([[mat(T[i,j]).trace() for j in range(l)]
                       for i in range(l)]).det()==f**(l-1)
        pts=[]
        for b in product(range(2),repeat=l-1):
            v=(1,)+b
            if all((sum(x*y for x,y in zip(v,a))-v[i]*v[j])%2==0
                   for (i,j),a in T.items()):
                pts.append(b+((c-sum(b))%2,))
        assert len(pts)==l
        if gamma is None:return pts
        norm=abs(int(mat(gamma).det()))
        assert norm>1 and norm&(norm-1)==0 and (norm.bit_length()-1)%2==1
        places=[next(b for b in pts if
                     (gamma[0]+sum(gamma[k+1]*b[(j+k)%l] for k in range(l-1)))%2==0)
                for j in range(l)]
        assert len(set(places))==l
        return norm,places


def bits_cancel(es):
    y=0
    for e in es:y^=1<<e
    return y


@cache
def phi2(d):
    rad=prod(int(q) for q in factorint(d))
    return sum(1<<(a[0]*(d//rad)) for a,c in Poly(cyclotomic_poly(rad,X),X).terms() if int(c)%2)


def rem2(a,b):
    while a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a


def reduce_rad(a,d):
    rad=prod(int(q) for q in factorint(d))
    k=d//rad
    p=phi2(rad)
    mask=(1<<k)-1
    out=0
    for i in range(rad):
        v=(a>>(k*i))&mask
        r=rem2(1<<i,p)
        while r:
            h=r&-r
            out^=v<<(k*(h.bit_length()-1))
            r^=h
    return out


def rank(a):
    D={}
    for x in a:
        while x and x.bit_length() in D:x^=D[x.bit_length()]
        if x:D[x.bit_length()]=x
    return len(D)


def q3(n):
    M=1<<(n.bit_length()-1)
    return 6*M<=4*n<7*M


def actual_digit(n,d):
    M=1<<(n.bit_length()-1)
    assert q3(n) and M>=16
    a=Counter()
    for j in range(M//4,n+1,M//4):
        t=j;u=M
        while t%2==0:
            t//=2;u//=2
        a[j%d]+=u*pow(t,-1,8)
    b=Counter({0:-1})
    for (i,c),(j,e) in product(a.items(),repeat=2):
        b[(i-j)%d]+=c*e
    assert all(x%4==0 for x in b.values())
    return [i for i,x in b.items() if x%8==4]


def ram(d,j):
    return sum(int(a)*int(mobius(d//a)) for a in divisors(gcd(d,j)))


def exact_dyadic(n,field,cut,places):
    f=field.f
    assert n%cut==cut%f==0
    w=[0]*field.l
    rational=0
    tested=0
    for d0 in divisors(n):
        d=int(d0)
        if d==1:continue
        if d%cut:
            rational^=(ram(d,1)+ram(d,3))%2
            continue
        v=actual_digit(n,d)
        buf=bytearray((d+7)//8)
        for a in range(1,(d+1)//2):
            if gcd(a,d)!=1 or field.lab[a%f]:continue
            for j in v:
                e=(a*j)%d
                buf[e>>3]^=1<<(e&7)
        trace=int.from_bytes(buf,"little")
        expect=0
        for j in (1,3):
            h=gcd(d,j);D=d//h;J=j//h
            if D%f:
                assert f==63 and field.l==3 and D%9!=0
                # E intersects this descended conductor trivially.
                scalar=int(totient(d))//(3*int(totient(D)))*ram(D,J)%2
                rational^=scalar
                expect^=scalar
                continue
            m=D//f
            if gcd(m,f)!=1:continue
            coefficient=int(totient(d))//int(totient(D))*ram(m,J)%2
            if coefficient:
                g=field.lab[J*pow(m,-1,f)%f]
                w[g]^=1
                expect^=bits_cancel(i*(d//f) for i in field.C[g])
        assert reduce_rad(trace^expect,d)==0,(n,f,cut,d)
        tested+=1
    out=[(sum(a*b for a,b in zip(w,z))+rational)%2 for z in places]
    print("dyadic",n,f,cut,tested,w,rational,out)
    return out


def band_digit(n,p,M,z):
    assert z!=1
    p2=p*p
    x=pow(z,p,p2)
    a,r=divmod(n//(M//p),p)
    inv=[0,1]+[0]*max(0,r-1)
    for i in range(2,r+1):inv[i]=p-(p//i)*inv[p%i]%p
    t=0;y=1
    for i in range(1,r+1):
        y=y*z%p;t=(t+y*inv[i])%p
    carry=lambda x:((pow(x,p,p2)+p2-x)%p2)//p
    L=carry(z-1)-carry(z)
    S=((1-pow(z,a,p))*L+(pow(z,a,p)-pow(z,a+1,p))*t)*pow(1-z,-1,p)%p
    V=M+p*S
    y=1
    for j in range(1,a+1):
        y=y*x%p2;V=(V+y*pow(j,-1,p2))%p2
    assert V and V%p==0
    return V//p


def ratio_bits(field,p,d,z,gamma):
    f,l=field.f,field.l
    w=pow(int(primitive_root(p)),(p-1)//f,p)
    eta=[sum(pow(w,a,p) for a in c)%p for c in field.C]
    vals=[(gamma[0]+sum(gamma[k+1]*eta[(k+j)%l] for k in range(l-1)))%p for j in range(l)]
    v=pow(z,d//f,p)
    label=field.lab[next(i for i in field.lab if pow(w,i,p)==v)]
    bits=[int(pow(vals[(j+label)%l]*pow(vals[(j+label+1)%l],-1,p)%p,(p-1)//2,p)==p-1)
          for j in range(l)]
    return label,bits


def below(n,field,cut,allowed,gamma):
    rad=[int(v) for v in factorint(n)]
    count=[0,0,0,0]
    rows=[]
    totals=[0]*field.l
    for pp in primerange(3,n//2+1):
        p=int(pp)
        if p%field.f not in allowed:continue
        assert gcd(p,n)==1
        M=p
        while M*p<=n:M*=p
        m=n//M
        if m<2:continue
        count[0]+=1
        H=nmod_poly([pow(j,-1,p) for j in range(1,m+1)],p)
        x=nmod_poly([0,1],p)
        d0=(x.pow_mod(n,H)-1).gcd(H)
        if not d0.degree():continue
        count[1]+=1
        for a,_ in d0.factor()[1]:
            count[2]+=1
            if a.degree()%2==0:continue
            d=n
            for r in rad:
                while d%r==0 and x.pow_mod(d//r,a).is_one():d//=r
            if d%cut:continue
            assert a.degree()==1
            count[3]+=1
            z=-int(a[0])%p
            digit=band_digit(n,p,M,z)
            j,bits=ratio_bits(field,p,d,z,gamma)
            rows.append((p,d,z,digit,j,bits))
            totals=[a^b for a,b in zip(totals,bits)]
    print("below",n,cut,count,rows,totals)
    return totals,count


def above_control(field,gamma):
    n,p=441,883
    x=nmod_poly([0,1],p)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    G=(x**n-1)//(x-1)
    D=F.gcd(G)
    assert D==x+103
    z=p-103
    d=next(j for j in divisors(n) if pow(z,int(j),p)==1)
    zz=pow(z,p,p*p)
    V=sum(pow(zz,j,p*p)*pow(j,-1,p*p) for j in range(1,n+1))+1
    assert V%p==0 and V%(p*p)!=0 and d%63==0
    lab,bits=ratio_bits(field,p,int(d),z,gamma)
    assert bits==[1,1,0]
    print("signed above-degree p=883, actual valuation one",d,z,(V%(p*p))//p,lab,bits)


def main():
    c=Periods([(9,2,2,1),(7,3,2,1)],3)
    assert c.primitive_rank()==2 and c.primitive_rank(3)==1
    gamma=(2,-1,1)
    norm,places=c.model(gamma)
    assert norm==8 and places==[(1,1,0),(0,1,1),(1,0,1)]
    for n,cut,expected in [
        (441,63,[1,0,1]), (1750329,63,[0,0,0]), (1750329,189,[1,0,1]),
        (423801,63,[0,0,0]), (423801,1953,[1,0,1])]:
        assert exact_dyadic(n,c,cut,places)==expected
    t,cnt=below(441,c,63,{1,4,16},gamma)
    assert t==[0,1,1] and cnt==[4,1,1,1]
    t,cnt=below(1750329,c,189,{1,4,16},gamma)
    assert t==[0,1,1] and cnt==[5765,7,7,2]
    t,cnt=below(423801,c,1953,{1,4,16},gamma)
    assert t==[0,1,1] and cnt==[1562,5,5,2]
    above_control(c,gamma)

    E=Periods([(25,2,4,1),(11,2,2,4)],5)
    assert E.primitive_rank()==4
    g=(-2,-3,-2,4,0)
    norm,places=E.model(g)
    assert norm==32768
    assert exact_dyadic(27225,E,2475,places)==[1,0,1,1,1]
    t,cnt=below(27225,E,2475,{1,16,86,246,256},g)
    assert t==[0]*5 and cnt[-1]==0

    # Both [2] and [3] vanish, so the old cutoff fails; the 9-layer does not.
    F=Periods([(307,5,102,1)],3)
    assert F.lab[3]==0 and F.primitive_rank()==3
    places=F.model()
    assert exact_dyadic(848241,F,307,places)==[0]*3
    assert sum(exact_dyadic(848241,F,2763,places))==2

    # Exact obstruction when 3 is absent from the degree.
    J=Periods([(643,11,214,1)],3)
    assert J.lab[3]==0
    places=J.model()
    assert q3(643**2)
    for cut in [643,643**2]:
        assert exact_dyadic(643**2,J,cut,places)==[0,0,0]

    # A genuinely wild higher-order primitive block and its imprimitive image.
    H=Periods([(27,2,2,1),(19,2,2,8)],9)
    assert H.primitive_rank()==6 and H.primitive_rank(3)==2
    print("prime-power projection and adaptive cutoff certificates PASS")


if __name__=="__main__":
    main()
