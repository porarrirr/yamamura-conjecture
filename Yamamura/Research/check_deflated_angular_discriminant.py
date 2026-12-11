"""Exact deflation of the actual p>n regular/angular discriminant."""
from time import monotonic

from flint import fmpz_mod_poly_ctx, nmod_poly
from sympy import isprime, primerange


def polys(n,p,t=1):
    z=nmod_poly([0,1],p)
    S=(z**n-1)//(z-1)
    F=nmod_poly([t%p]+[pow(j,-1,p) for j in range(1,n+1)],p)
    return S,F


def check(n,p,t=1,expect=None,factor=False,depth=False):
    assert p>n and n%2 and isprime(p)
    S,F=polys(n,p,t)
    assert F.derivative()==S
    D=S.gcd(F); m=D.degree()
    S0=S//D; G,R0=divmod(F,D*D)
    assert not R0 and G.gcd(D)==1 and G.gcd(G.derivative())==1
    d=G.degree()
    a=int(G[d])
    disc=int(G.resultant(G.derivative()))*pow(a,-1,p)*(-1)**(d*(d-1)//2)%p
    R=int(S0.resultant(F))
    assert R and disc
    if m:
        P=int(D[0])*(-1)**m % p
        assert pow(P,(p-1)//2,p)==1
        k=int(D.resultant(D.derivative()))
        w=int(S0.resultant(D))
        den=pow(2,m,p)*P*int(D(1))*k*k%p
        # Exact equality, not only equality of quadratic characters.
        assert R==(-1)**((n-1)//2)*pow(n,m-1,p)*w*w*disc*pow(den,-1,p)%p
    else:
        assert R==(-1)**((n-1)//2)*pow(n,-1,p)*disc%p
    if factor:
        assert all(e==1 for _,e in G.factor()[1])
        cycles=len(G.factor()[1])
        assert pow(disc,(p-1)//2,p)==(1 if (d-cycles)%2==0 else p-1)
    out=None
    if depth and m:
        M=p*p
        C=fmpz_mod_poly_ctx(M)
        F2=C([t%M]+[pow(j,-1,M) for j in range(1,n+1)])
        rem=F2 % C([int(c) for c in D.coeffs()])
        coeff=[int(c) for c in rem.coeffs()]
        assert all(c%p==0 for c in coeff)
        angular=int(D.resultant(nmod_poly([c//p for c in coeff],p)))
        if angular:
            # Every residue orbit is depth one, so total valuation is m.
            word=(-1)**((n-1)//2)*n*R*angular%p
            decoupled=pow(2*n,m,p)*int(D(1))*disc*angular%p
            assert pow(word,(p-1)//2,p)==pow(decoupled,(p-1)//2,p)
            out=(m,word,pow(word,(p-1)//2,p))
    if expect is not None:
        assert out==expect
    return m,out


def lower_band(n,p):
    assert n>=p and n%p and n%2
    pe=p
    while pe*p<=n:
        pe*=p
    b=n//pe
    z=nmod_poly([0,1],p)
    H=nmod_poly([0]+[pow(i,-1,p) for i in range(1,b+1)],p)
    S=(pow(z,n,H*(z-1))-1)//(z-1)
    D=S.gcd(H)
    m=D.degree()
    if m==0:
        return 0
    S0=((pow(z,n,H*D*(z-1))-1)//(z-1))//D
    J=H//D
    s0deg=n-1-m
    RR=lambda K: (-1)**(s0deg*K.degree())*int(K.resultant(S0))%p
    R=RR(H)
    P=int(D[0])*(-1)**m % p
    assert pow(P,(p-1)//2,p)==1
    der=int(D.resultant(D.derivative()))
    den=P*int(D(1))*der%p
    assert den and R
    assert RR(D)==pow(n,m,p)*pow(den,-1,p)%p
    assert R==pow(n,m,p)*RR(J)*pow(den,-1,p)%p
    return m


def upper_probe_scan(bound,strides):
    from sympy import primitive_root
    trials=pairs=0
    for q0 in primerange(5,bound+1):
        q=int(q0);n=q*q
        z=1<<(n.bit_length()-1)
        if not 6*z<=4*n<7*z:
            continue
        for k in strides:
            p=k*n+1
            if not isprime(p):
                continue
            trials+=1
            S,F=polys(n,p)
            D=S.gcd(F)
            if D.degree()<2:
                continue
            g=pow(int(primitive_root(p)),k,p)
            z=pow(g,q,p)
            labs={pow(z,j,p):pow(j,(q-1)//2,q) for j in range(1,q)}
            upper=[]
            for f,_ in D.factor()[1]:
                assert f.degree()==1
                x=-int(f[0])%p
                if pow(x,q,p)!=1:
                    upper.append((x,labs[pow(x,q,p)]))
            if len(upper)>=2:
                pairs+=1
                print("actual primitive pair",q,p,upper)
                check(n,p,depth=True)
    print("scoped split probe trials",trials,"top pairs",pairs,"root bound",bound)

def mixed_depth_shift():
    # The same mod-p top pair as #663, but lift the constant to
    # eliminate precisely one first digit. This row is not actual F_n.
    n,p,t=79**2,37447,599158352
    S,F=polys(n,p,t)
    D=S.gcd(F); G=F//(D*D)
    z=nmod_poly([0,1],p)
    assert D==(z-27003)*(z-9496)
    R=int((S//D).resultant(F))
    disc=int(G.resultant(G.derivative()))*n*(-1)**(G.degree()*(G.degree()-1)//2)%p
    digs=[]
    M=p**3
    for x in (27003,9496):
        w=pow(x,p*p,M)
        assert pow(w,n,M)==1
        A=(t+sum(pow(w,j,M)*pow(j,-1,M) for j in range(1,n+1)))%M
        v=0
        while A and A%p==0:
            A//=p
            v+=1
        digs.append((v,A%p))
    assert digs==[(2,18417),(1,30875)]
    product=digs[0][1]*digs[1][1]
    word=n*R*product%p
    deflated=pow(2*n,2,p)*int(D(1))*disc*product%p
    assert (word,deflated)==(36570,26970)
    assert pow(word,(p-1)//2,p)==pow(deflated,(p-1)//2,p)
    print("shifted mixed-depth pair",digs,word,deflated)


def main():
    start=monotonic()
    rows=sing=0
    for s in range(3,28,2):
        n=s*s
        for p0 in list(primerange(n+1,n+300))[:16]:
            p=int(p0)
            m,out=check(n,p,factor=(s<=13),depth=True)
            rows+=1
            sing+=int(m>0)
    # Actual p>n inseparable reductions, including a nonsplit degree-two orbit.
    m,out=check(21,41,factor=True,depth=True)
    assert m==2 and out is not None
    assert len(polys(21,41)[0].gcd(polys(21,41)[1]).factor()[1])==1
    print("actual nonsplit",21,41,out)
    m,out=check(25,31,factor=True,depth=True)
    assert m==2 and out is not None
    print("actual split pair",25,31,out)
    m,out=check(79**2,37447,t=568057,depth=True)
    assert m==2 and out is not None and out[-1]==1
    print("shifted upper pair",79,37447,out)
    mixed_depth_shift()
    below=[]
    for n,p in [(25,3),(25,11),(441,113),(323**2,26083),(29**2,59),(81305**2,71)]:
        below.append((n,p,lower_band(n,p)))
    print("below-degree controls",below)
    print(rows,"actual square-degree controls;",sing,"singular;",
          round(monotonic()-start,3),"s")


if __name__=="__main__":
    from argparse import ArgumentParser
    ap=ArgumentParser()
    ap.add_argument("--scan",type=int)
    ap.add_argument("--strides",type=int,nargs="+",default=[4,6,10,12,16,18,22,24,28,30])
    opt=ap.parse_args()
    main()
    if opt.scan is not None:
        upper_probe_scan(opt.scan,opt.strides)
