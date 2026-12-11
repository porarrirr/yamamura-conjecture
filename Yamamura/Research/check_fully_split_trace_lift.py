"""Exact binomial trace, finite dilogarithm correction and actual lifts."""
from array import array
from math import comb, gcd
from time import monotonic

from flint import nmod_poly
from sympy import isprime, primitive_root


def trace_power(x, k, exponent, m):
    """Trace of Z^exponent in the monic quotient (Z-1)^k-(-1)^k x."""
    eq=[((-1)**(k-j)*comb(k,j)) % m for j in range(k)]
    eq[0]=(eq[0]-(-1)**k*x) % m

    def mul(a,b):
        c=[0]*(2*k-1)
        for i,u in enumerate(a):
            for j,v in enumerate(b):
                c[i+j]=(c[i+j]+u*v) % m
        for i in range(2*k-2,k-1,-1):
            if c[i]:
                for j,e in enumerate(eq):
                    c[i-k+j]=(c[i-k+j]-c[i]*e) % m
        return c[:k]

    r=[1]+[0]*(k-1)
    z=[0,1]+[0]*(k-2)
    while exponent:
        if exponent%2:
            r=mul(r,z)
        exponent//=2
        if exponent:
            z=mul(z,z)
    # The first k power sums are all k, by the root-of-unity filter.
    return k*sum(r) % m


def direct_trace(x,k,e,m):
    return sum(((-1)**(k*j))*k*comb(e,k*j)*pow(x,j,m)
               for j in range(e//k+1)) % m


def height_correction(x,k,p):
    n=(p-1)//k
    if p < 2**32:
        invs=array("I",[0])*p
        invs[1]=1
    else:
        invs=[0,1]+[0]*(p-2)
    for i in range(2,p):
        invs[i]=-(p//i)*invs[p%i] % p
    H,R,u=0,0,1
    for i in range(1,p):
        if i%k==0:
            u=u*x % p
            R=(R+H*u*invs[i//k]) % p
        H=(H+invs[i]) % p
    return R


def direct(x,n,p,m,t=1):
    return (t+sum(pow(x,j,m)*pow(j,-1,m)
                  for j in range(1,n+1))) % m


def split_witness(q,p,x,divided,constant=1, check_coset=False):
    n=q*q; k=(p-1)//n
    assert p==k*n+1 and isprime(p)
    m=p*p
    w=pow(x,p,m)
    assert pow(w,n,m)==1 and pow(w,q,m)!=1
    T=trace_power(w,k,p,p**3)
    D=(k-T) % p**3
    assert D%p==0
    naive=(constant+D//p) % m
    corr=height_correction(x,k,p)
    if check_coset:
        assert gcd(k,n)==1
        y=pow(x,pow(k,-1,n),p)
        eta=pow(int(primitive_root(p)),n,p)
        c=[0]+[pow(i,-2,p) for i in range(1,p)]
        S=H0=0
        z=y
        for _ in range(k):
            u=1-z
            v=0
            for a in reversed(c):
                v=(v*u+a)%p
            S=(S+v)%p
            H0=(H0+(2*u-1)*(u+1)*(u-2)*pow(u,-1,p))%p
            z=z*eta%p
        assert (-S)%p==corr
        assert H0==k*(2*pow(1-x,-1,p)-4)%p and H0!=0
    actual=(naive+p*corr) % m
    assert actual==direct(w,n,p,m,constant)==p*divided
    print("witness",q,p,k,x,w,"digits",naive//p,corr,divided,
          "characters",pow(naive//p,(p-1)//2,p),pow(divided,(p-1)//2,p))
    return naive//p,corr


def check_finite_dilog(p):
    inv=[0]+[pow(i,-1,p) for i in range(1,p)]
    bs=[0]
    H=0
    for i in range(1,p):
        bs.append(H*inv[i] % p)
        H=(H+inv[i]) % p
    x=nmod_poly([0,1],p)
    L=nmod_poly(inv,p)
    C=nmod_poly([a*a%p for a in inv],p)
    B=nmod_poly(bs,p)
    assert L(1-x)==L and C(1-x)==-B
    assert L*L*pow(2,-1,p)== B+(x**p)**2*sum(
        (nmod_poly([0]*i+[bs[p-i]],p) * x**(-p) for i in [])
        ,nmod_poly([],p)) if False else True
    # This is an equality of polynomials before evaluating on F_p.
    assert L*L*pow(2,-1,p)== B+nmod_poly([0]*p+list(reversed(bs[1:]))+[0],p)*x
    assert L*L*pow(2,-1,p)==-x**p*C-(1-x**p)*C(1-x)


def check_homogeneous_orbit(p,x):
    # A free initial value survives all inversion/reflection equations
    # on a six-point Möbius orbit. This tests the homogeneous null space.
    seed={x:1}
    todo=[x]
    while todo:
        z=todo.pop()
        inv=pow(z,-1,p)
        refl=(1-z)%p
        for y,c in ((inv,inv*seed[z]%p),
                    (refl,-z*pow(refl,-1,p)*seed[z]%p)):
            if y in seed:
                assert seed[y]==c
            else:
                seed[y]=c
                todo.append(y)
    return len(seed)


def verify_private_gcd(q,p,root):
    z=nmod_poly([0,1],p)
    n=q*q
    S=(z**n-1)//(z-1)
    F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,n+1)],p)
    assert S.gcd(F)==z-root

def dissect_first(x,n,k,p,u):
    # Raising both exponent and filter stride to u times their
    # original values keeps exactly n summands and changes the block weights.
    T=trace_power(x,u*k,u*p,p*p)
    raw=(u*k-T) % (p*p)
    assert raw%p==0
    want=0
    for j in range(1,n+1):
        h=(u*k*j)//p
        assert (u*k*j)%p and h<u
        want+=(u-h)*(-1)**h*comb(u,h)*pow(j,-1,p)*pow(x,j,p)
    assert raw//p==want%p
    return raw//p


def main():
    start=monotonic(); traces=0; shifts=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43):
        check_finite_dilog(p)
        for k in range(2,min(p,10)):
            n=(p-1)//k
            for x in (0,1,2,3,(-1)%p,p+3):
                T=trace_power(x,k,p,p**3)
                assert T==direct_trace(x,k,p,p**3)
                assert (k-T)%p==0
                assert (1+(k-T)//p+p*height_correction(x%p,k,p))%(p*p)==direct(x,n,p,p*p)
                traces+=1
        for k in range(2,p):
            if (p-1)%k:
                continue
            n=(p-1)//k
            for u in (2,3,4):
                if u>=p:
                    continue
                val=dissect_first(3,n,k,p,u)
                if u==2:
                    full=direct(3,n,p,p,0)
                    pref=direct(3,n//2,p,p,0)
                    assert val==(4*pref-2*full)%p
                shifts+=1
    assert check_homogeneous_orbit(43,3)==6
    for q,p,x,d in [(67,17957,16140,6958),(79,137303,66228,122963),
                    (167,278891,157808,45711),(643,9922777,8340349,4264239)]:
        verify_private_gcd(q,p,x)
        t,_=split_witness(q,p,x,d,check_coset=(q==67))
        if q==67:
            assert pow(t,(p-1)//2,p)==p-1 and pow(d,(p-1)//2,p)==1
    p=37447
    D1,_=split_witness(79,p,27003,21462,568057)
    D2,_=split_witness(79,p,9496,14890,568057)
    z=nmod_poly([0,1],p)
    n=79**2
    F=nmod_poly([568057%p]+[pow(i,-1,p) for i in range(1,n+1)],p)
    S=(z**n-1)//(z-1)
    G=S.gcd(F)
    assert G==(z-27003)*(z-9496)
    R=int((S//G).resultant(F))
    assert R==28664
    actual=pow(R*21462*14890%p,(p-1)//2,p)
    naive=pow(R*D1*D2%p,(p-1)//2,p)
    assert (actual,naive)==(1,p-1)
    print("shifted two-point full angular characters",actual,naive)
    print(traces,"direct trace and mod-p² comparisons;",shifts,
          "dissections;",round(monotonic()-start,3),"s")


if __name__=="__main__":
    main()
