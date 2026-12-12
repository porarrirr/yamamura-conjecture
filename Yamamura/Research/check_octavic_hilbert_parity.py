"""Finite parity identities and exact two-sector below-degree support at 953²."""
from itertools import product
from math import comb
from flint import nmod_poly
from sympy import primerange


def bits(mask, k):
    return (mask >> k)&1


def cyclic_at(e,u,d,k,m=8):
    return sum(d*bits(e,j)*bits(e,(j+k)%m)
               + bits(e,j)*bits(u,(j+k)%m)
               + bits(u,j)*bits(e,(j+k)%m) for j in range(m))%2


def aug(w,j):
    return sum(w[i]*comb(i,j) for i in range(j,len(w)))%2


def rot(w,j,m):
    return ((w<<j)|(w>>(m-j)))% (1<<m)



def exhaustive():
    masks=[x for x in range(256) if x.bit_count()%2==0]
    count=0
    for e,u,d in product(masks,masks,range(2)):
        w=[cyclic_at(e,u,d,k) for k in range(8)]
        assert aug(w,2)==d*((e&0xaa).bit_count()%2)
        count+=1
    for m in (1,2,4):
        for a in product(range(2),repeat=m):
            assert aug(a*(8//m),2)==0
    print(count,'split square-local words; all proper-period words',flush=True)
    m=4
    for e,u,s,v in product(range(16),repeat=4):
        f=[cyclic_at(e,u,0,k,m) for k in range(m)]
        ep=e^s^rot(s,2,m)
        up=u^v^rot(v,2,m)
        g=[cyclic_at(ep,up,0,k,m) for k in range(m)]
        assert aug(f,2)==aug(g,2)


def low_support(q):
    n=q*q
    H=(q-1)//8
    assert H%2==1 and q%24==17
    sizes=[d for d in range(1,2*H+1) if 2*H%d==0]
    checks=[0,0,0]
    ans=[]
    for p in map(int,primerange(3,n+1)):
        if pow(p,2*H,q)!=1:continue
        f=next(a for a in sizes if pow(p,a,q)==1)
        groups=(p%4==3 and H%f==0,p%8 in (3,5),H%f==0)
        if not any(groups):continue
        E=p
        while E*p<=n:E*=p
        b=n//E
        if b-1<f:continue
        for j in range(3):checks[j]+=groups[j]
        A=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        X=nmod_poly([0,1],p)
        g=A.gcd(X.pow_mod(n,A)-1)
        if g(1)==0:g//=X-1
        if g.degree():ans.append((groups,p,f,g))
    print('sector checks',checks,'support',ans,flush=True)
    assert len(ans)==1 and ans[0][:3]==((True,True,True),1907,1)
    p=1907
    assert ans[0][3]==nmod_poly([-1461,1],p)*nmod_poly([-1094,1],p)
    assert pow(1461,q,p)==pow(1094,q,p)==1
    j=next(j for j in range(q) if pow(1461,j,p)==1094)
    assert pow(j,(q-1)//2,q)==q-1
    # No other conductor at 1907 can divide the harmonic gcd.
    assert pow(p,q-1,n)!=1
    depth=[]
    for x in (1461,1094):
        z=pow(x,p,p*p)
        v,power=p,1
        for i in range(1,n+1):
            power=power*z%(p*p)
            c=pow(i//p,-1,p*p) if i%p==0 else p*pow(i,-1,p*p)
            v=(v+power*c)%(p*p)
        assert v%p==0 and v!=0
        depth.append(v//p)
    assert depth==[551,404]
    print('depth-one opposite labels',j,depth,flush=True)
    assert (16*n)//(1 << (n.bit_length()-1))==27
    assert 476*p<n-1<n+1<477*p and pow(n,-1,p)==4
    later=[[ (v-1-cut*pow(n,-1,p))%p for v in depth] for cut in (0,1)]
    assert later==[[550,403],[546,399]]
    print('both recurrent top digits',later,flush=True)
    return depth


def actual_angular(depth):
    q,p,b=953,1907,476
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    X=nmod_poly([0,1],p)
    r=X.pow_mod(q,H)
    assert r.degree()<H.degree() and H.degree()%2==0
    low=[1]*8
    top=[1]*8
    e=0
    for k in range(q-1):
        x=pow(1461,pow(3,k,q),p)
        h=int(H(x))
        if not h:
            h=dict(zip((1461,1094),depth))[x]
            e^=1<<(k%8)
        low[k%8]=low[k%8]*h%p
        rem=r-x
        u=int(H.resultant(rem))*pow(int(H[b]),q-rem.degree(),p)%p
        if k<5:
            assert u==int((X**q-x).resultant(H))
        assert u
        top[k%8]=top[k%8]*u%p
    def mask(L):
        return sum((1<<k) for k,a in enumerate(L) if pow(a,(p-1)//2,p)==p-1)
    a,b=mask(low),mask(top)
    assert (e,a,b)==(33,30,40)
    f=[cyclic_at(e,a^b,1,k) for k in range(8)]
    g=[cyclic_at(e,a^rot(b,2,8),1,k) for k in range(8)]
    assert f==[0,0,1,1,0,1,1,0] and g==[0,1,1,0,0,0,1,1]
    assert aug(f,6)^aug(g,6)==1
    print('octic low/top units',low,top,'contrast',aug(f,6)^aug(g,6),flush=True)


if __name__=='__main__':
    exhaustive()
    actual_angular(low_support(953))
