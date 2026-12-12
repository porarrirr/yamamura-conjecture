"""Exact 3-by-3 seed rank reference and mixed order-two field controls."""
from itertools import product
from math import gcd, isqrt, lcm

from sympy import cyclotomic_poly, isprime, primerange, symbols
from sympy.ntheory.modular import crt

TAGS=[(i,j) for i,j in product(range(3),repeat=2) if i or j]


def G(i,j):
    return 2**(3**i*11**j)+1


def atom(i,j):
    if not i:return G(i,j)//G(i,j-1)
    if not j:return G(i,j)//G(i-1,j)
    return G(i,j)*G(i-1,j-1)//(G(i-1,j)*G(i,j-1))


def stripped(z):
    for r in (3,11):
        while z%r==0:z//=r
    return z


def band(n,p):
    P=1
    while P*p<=n:P*=p
    return n//P


def seed_checks():
    x=symbols('x')
    ss=[atom(i,j) for i,j in TAGS]
    for (i,j),z in zip(TAGS,ss):
        assert z==int(cyclotomic_poly(2*3**i*11**j,x).subs(x,2))
        t=stripped(z)
        assert (t==1 and z==3) if (i,j)==(1,0) else isqrt(t)**2<t
    assert all(stripped(gcd(a,b))==1
               for i,a in enumerate(ss) for b in ss[:i])
    print('eight distinct actual-specialization seed formulas; seven private odd parts',flush=True)
    return ss


def reference(ss):
    # This is a common real-reference size, not an actual square degree.
    for k in range(17,30):
        for t in range(151,175):
            X=(1<<k)*t//100
            assert 6*(1<<k)<4*X<7*(1<<k)
            if any(band(X,p)!=1 for p in [2,3,5,7]):continue
            piv={}
            data=[]
            for r in primerange(X//3+1,(X+1)//2):
                if r%165!=2 or any(z%r==0 for z in ss):continue
                row=sum((pow(z%r,(r-1)//2,r)==r-1)<<i for i,z in enumerate(ss))
                w=row
                while w and w.bit_length() in piv:w^=piv[w.bit_length()]
                if w:
                    piv[w.bit_length()]=w
                    assert band(X,r)==2
                    data.append((r,row))
                if len(piv)==8:
                    print("common Q3 rank-eight probe reference",X,data,flush=True)
                    return
    raise AssertionError("did not find full-rank reference")


def mixed_inertia():
    for u,v in [(3,19),(11,43)]:
        n=(u*v)**2
        H=1<<(n.bit_length()-1)
        assert 6*H<4*n<7*H and u%8==v%8==3
        for a,b in product((-1,1),repeat=2):
            r=int(crt([u*u,v*v],[a,b])[0])
            p=next(r+k*n for k in range(50) if isprime(r+k*n))
            lu=-1 if pow(p%u,(u-1)//2,u)==u-1 else 1
            lv=-1 if pow(p%v,(v-1)//2,v)==v-1 else 1
            assert lu*lv==a*b and (p*p)%n==1
            assert (a==b)==(p%n in (1,n-1))
            print("degree",n,"sample prime",p,"CRT",a,b,"quadratic Frobenius",lu*lv,flush=True)



def actual_anchor(ss):
    # Two Pocklington certificates using a known power of 19
    # greater than the square root of each degree multiplier.
    u=108956992464302719610391534493872077759740777413809169235546059605981390801653014624742322259445710429312595860866774150775023818235604222947811475635982101605575353067294433476347703111619
    v=108956992464302719610391534493884807787363907033853524725901399272055185822131264133113895177514268977412051871813342271648394620021292516748461169222280001181309082391390334191176704902539
    T=42439129824447471520208553699316782082156065318222202558554334018390269381432740632277521846921
    t=T
    while t%19==0:t//=19
    assert t==1 and isprime(19)
    for q,w in [(u,3),(v,2)]:
        assert T*T>q and (q-1)%T==0
        assert pow(w,q-1,q)==1 and gcd(pow(w,(q-1)//19,q)-1,q)==1
    n=(u*v)**2
    H=1<<(n.bit_length()-1)
    auxiliary=[16892207,16893197,16893857,16894847,16896167,16897817,16898477,16899137]
    expect=[192,28,44,107,146,206,29,231]
    A=lcm(*(r-1 for r in auxiliary),8)
    assert n.bit_length()==2499 and 6*H<4*n<7*H
    assert u%A==3 and v%A==11 and u%8==v%8==3
    assert all((q-1)%r for q in [u,v] for r in [3,5,7,11])
    assert all(band(n,p)==1 for p in [2,3,5,7])
    for r,row in zip(auxiliary,expect):
        assert isprime(r) and band(n,r)==2 and 2*r**104<=n<3*r**104
        w=0
        mats=[]
        for i,j in TAGS:
            z=lambda a,b:(pow(2,u**a*v**b,r)+1)%r
            if not i:val=z(i,j)*pow(z(i,j-1),-1,r)%r
            elif not j:val=z(i,j)*pow(z(i-1,j),-1,r)%r
            else:val=z(i,j)*z(i-1,j-1)*pow(z(i-1,j)*z(i,j-1),-1,r)%r
            mats.append(val)
        assert mats==[x%r for x in ss]
        assert sum((pow(x,(r-1)//2,r)==r-1)<<i for i,x in enumerate(mats))==row
    assert all(any((mask&row).bit_count()%2 for row in expect) for mask in range(1,256))
    for e,cover in [(1,{2:3,4:5,6:241,8:3,10:11}),(-1,{2:193,4:3,6:5,8:257,10:3})]:
        for j,p in cover.items():
            v0=j*n+e
            assert isprime(p) and 1<p<v0 and v0%p==0
    print("actual rank-eight strict-Q3 composite fixture",n.bit_length(),"bits; gap through 10*n",flush=True)

if __name__=="__main__":
    ss=seed_checks()
    reference(ss)
    actual_anchor(ss)
    mixed_inertia()
    for k in range(2,9):
        kernel=[w for w in product((-1,1),repeat=k)
                if all(w[0]*v==1 for v in w[1:])]
        assert kernel==[(-1,)*k,(1,)*k]
    print("only global signs split in the full pairwise quadratic field",flush=True)
