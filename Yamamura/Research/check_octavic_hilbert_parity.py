"""Finite parity identities and exact two-sector below-degree support at 953²."""
from itertools import product
from flint import nmod_poly
from sympy import primerange


def bits(mask, k):
    return (mask >> k)&1


def cyclic_at(e,u,d,k,m=8):
    return sum(d*bits(e,j)*bits(e,(j+k)%m)
               + bits(e,j)*bits(u,(j+k)%m)
               + bits(u,j)*bits(e,(j+k)%m) for j in range(m))%2


def aug2(w):
    return sum(w[i] for i in range(8) if i&2)%2


def exhaustive():
    masks=[x for x in range(256) if x.bit_count()%2==0]
    count=0
    for e,u,d in product(masks,masks,range(2)):
        w=[cyclic_at(e,u,d,k) for k in range(8)]
        assert aug2(w)==d*((e&0xaa).bit_count()%2)
        count+=1
    for m in (1,2,4):
        for a in product(range(2),repeat=m):
            assert aug2(a*(8//m))==0
    print(count,'split square-local words; all proper-period words',flush=True)


def low_support(q):
    n=q*q
    H=(q-1)//8
    assert H%2==1 and q%24==17
    sizes=[d for d in range(1,2*H+1) if 2*H%d==0]
    checks=[0,0]
    ans=[]
    for p in map(int,primerange(3,n+1)):
        if pow(p,2*H,q)!=1:continue
        f=next(a for a in sizes if pow(p,a,q)==1)
        groups=(p%4==3 and H%f==0,p%8 in (3,5))
        if not any(groups):continue
        E=p
        while E*p<=n:E*=p
        b=n//E
        if b-1<f:continue
        for j in range(2):checks[j]+=groups[j]
        A=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
        X=nmod_poly([0,1],p)
        g=A.gcd(X.pow_mod(n,A)-1)
        if g(1)==0:g//=X-1
        if g.degree():ans.append((groups,p,f,g))
    print('sector checks',checks,'support',ans,flush=True)
    assert len(ans)==1 and ans[0][:3]==((True,True),1907,1)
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


if __name__=='__main__':
    exhaustive()
    low_support(953)
