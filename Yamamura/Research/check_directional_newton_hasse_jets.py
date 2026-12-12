#!/usr/bin/env python3
"""Directional Newton areal certificates and exact Hasse signs."""
from fractions import Fraction
from math import gcd,lcm
from flint import fmpz_poly as Z, nmod_poly as F, fmpz_mat
from sympy import jacobi_symbol


def interpolate(v):
    """Integer polynomial through 0,1,... by exact Newton differences."""
    X=Z([0,1])
    basis=Z([1])
    out=[Fraction(0)]*len(v)
    den=1
    v=list(map(int,v))
    for j in range(len(v)):
        c=Fraction(v[0],den)
        for k,a in enumerate(basis):
            out[k]+=c*int(a)
        v=[b-a for a,b in zip(v,v[1:])]
        basis*=X-j
        den*=j+1
    assert all(x.denominator==1 for x in out)
    return Z([int(x) for x in out])


def valunit(n,p):
    n=int(n)
    assert n
    e=0
    while n%p==0:
        n//=p
        e+=1
    return e,n%p


def hull(data,p):
    ans=[]
    for i,x in enumerate(data):
        if not x:
            continue
        v,u=valunit(x,p)
        while len(ans)>=2:
            j,b,_=ans[-2]
            k,c,_=ans[-1]
            if (c-b)*(i-k)<(v-c)*(k-j):
                break
            ans.pop()
        ans.append((i,v,u))
    return ans


def chi(x,p):
    x=int(x)%p
    assert x
    r=pow(x,(p-1)//2,p)
    assert r in (1,p-1)
    return 1 if r==1 else -1


def hsign(scalar,poly,p):
    hh=hull(scalar,p)
    M=F([1],p)
    seen=F([1],p)
    odd=1
    r=0
    for (i,e,u),(j,k,v) in zip(hh,hh[1:]):
        assert (e-k)%(j-i)==0
        depth=(e-k)//(j-i)
        pol=poly(j)
        assert pol.degree()==j and pol[j]==scalar[j]
        assert all(int(c)%p**k==0 for c in pol)
        f=F([int(c)//p**k for c in pol],p)*pow(v,-1,p)
        group,rem=divmod(f,seen)
        assert rem.is_zero() and group.degree()==j-i
        if depth%2:
            r+=j-i
            M*=group
            odd=odd*u*pow(v,-1,p)%p
        seen=f
    assert r==M.degree()
    disc=int(M.resultant(M.derivative()))*(-1)**(r*(r-1)//2) if r else 1
    total_depth,full=hh[0][1:]
    s=chi((-1)**(r*(r-1)//2)*pow(full,r,p)*odd*disc,p)
    return (s,s*chi(M(1),p)),M,total_depth,full,hh


def scalar_and_jet(G,A):
    m=G.degree()
    X=Z([0,1])
    K=interpolate([G.resultant(A+t) for t in range(m+1)])

    def directional(j):
        vals=[]
        for y in range(j+1):
            u=interpolate([G.resultant(A+t*(y-X)) for t in range(m+1)])
            vals.append(u[j])
        return interpolate(vals)
    return K,directional


def part(W,C):
    g=gcd(int(W),int(C))
    # Iterated squaring of the selected divisor saturates its support.
    while (h:=gcd(W,g*g))!=g:
        g=h
    return g


def content(f):
    g=0
    for z in f:
        g=gcd(g,int(z))
    return g


def smith_ratio(G,A,support,P):
    m=G.degree()
    X=Z([0,1])
    cols=[A*X**j % G for j in range(m)]
    S=fmpz_mat([[int(c[i]) for c in cols] for i in range(m)]).snf()
    determinants=[1]
    for j in range(m):
        assert S[j,j]
        determinants.append(determinants[-1]*abs(int(S[j,j])))
    c=[gcd(support,z) for z in determinants[::-1]]+[1]
    result=1
    first=1
    h=sum(jacobi_symbol(-1,c[j-1]//c[j])==-1 for j in range(1,m+1))
    pref=(-1)**(h*(h-1)//2)
    leading0=int(G.resultant(A))//c[0]
    active=[]
    for j in range(1,m+1):
        u,r=divmod(c[j-1]*c[j+1],c[j]**2)
        assert r==0
        if u==1:
            continue
        Q=P(j)
        assert all(int(a)%c[j]==0 for a in Q)
        Q=Z([int(a)//c[j] for a in Q])
        assert gcd(int(Q[j]*Q(1)),u)==1
        result*=int(jacobi_symbol(int(Q[j]*Q(1)),u))
        disc=int(Q.resultant(Q.derivative()))*(-1)**(j*(j-1)//2)//int(Q[j])
        first*=int(jacobi_symbol(leading0*int(Q[j])*disc,u))
        active.append((j,u))
    return result,active,pref*first


def cross_prime_reciprocity_control():
    from sympy.ntheory.modular import crt
    X=Z([0,1])
    roots=(2,3,4,5)
    ms=(11**5,19**5)
    M=ms[0]*ms[1]
    G=Z([1])
    for x in roots:G*=X-x
    A=Z([])
    for x,a,b in zip(roots,(3,2,1,0),(2,1,1,0)):
        c=int(crt(ms,[11**a,19**b])[0])
        N,R=divmod(G,X-x)
        assert R.is_zero()
        A+=c*pow(int(N(x)),-1,M)*N
    A=Z([int(c)%M for c in A])
    K,P=scalar_and_jet(G,A)
    s0=hsign(K,P,11)[0][0];s1=hsign(K,P,19)[0][0]
    assert s0==s1==-1
    assert smith_ratio(G,A,11**6*19**4,P)[2]==s0*s1
    print("two-prime reciprocity and polarization control passed",flush=True)


def degree25():
    n=25;p=31
    L=lcm(*range(1,n+1))
    G=Z([1]*n)
    A=Z([L]+[L//i for i in range(1,n+1)])
    for shift,out in ((0,(1,-1)),(124*L,(-1,1))):
        K,P=scalar_and_jet(G,A+shift)
        W=K[0]
        signs,odd,depth,u,vertices=hsign(K,P,p)
        assert signs==out and depth==2 and odd==F([8,-6,1],p)
        Q=P(2)
        E=gcd(31**2,content(P(1)))
        assert E==31 and E**2==31**2
        assert smith_ratio(G,A+shift,31**2,P)==(-1,[(2,31)],out[0])
        d=-int(Q.resultant(Q.derivative()))//int(Q[2])
        signed=(jacobi_symbol(-int(Q[2])*d,E),jacobi_symbol(-int(Q(1))*d,E))
        mu=jacobi_symbol(int(W)//(31**2),E)
        assert tuple(mu*a for a in signed)==out
        if shift==0:
            c=int(gcd(W,K[1]))
            assert c==31 and gcd(c,K[2])==1 and part(W,c)==31**2
            assert chi(u,p)==-1
        else:
            assert chi(u,p)==1
            assert (jacobi_symbol(-int(Q[2])*d,E),
                    jacobi_symbol(-int(Q(1))*d,E))==out
        print("degree25",shift,signs,str(odd),depth,u,vertices,flush=True)


def homogeneous_high_depth():
    p=31
    X=Z([0,1])
    for e,f in ((2,2),(3,3),(4,4),(1,3),(2,4)):
        a,b=p**e*14,p**f*10
        D0=a*b
        B1=a*(X-4)+b*(X-2)
        B2=(X-2)*(X-4)
        W=p**(e+f)
        E=gcd(W,content(B1))
        assert E==p**min(e,f)
        assert (E**2==W)==(e==f)
        assert ((W//E**2)==1)==(e==f)
        assert (e+f)%2==0
        d=4
        j=(jacobi_symbol(-d,E),jacobi_symbol(-int(B2(1))*d,E))
        s,*_=hsign([D0,int(B1[1]),1],lambda i:[Z([D0]),B1,B2][i],p)
        assert j==s==((-1,1) if e%2 else (1,1))
    print("homogeneous and mixed pairs: gcd certificate and Jacobi parity passed",flush=True)


def actual_heterogeneous():
    n=(41*95941603)**2
    p,e=83,9
    P=p**e
    R=[9,75,37,31]
    mod=p**3
    assert P<=n<p*P
    lead=n//P
    t=n//(P//p)%p
    k=n//(P//(p*p))%p
    assert (lead,t,k)==(82,64,0)
    steps=[]
    for r in R:
        z=pow(r,p*p,mod)
        assert pow(z,41,mod)==1
        y=pow(z,pow(p,e-2,41),mod)
        steps.append([pow(y,j,mod) for j in range(41)])
    v=[0]*4
    for i in range(1,n//(P//(p*p))+1):
        d=1
        while i%(d*p)==0:d*=p
        c=p*p//d*pow(i//d,-1,mod)%mod
        u=i%41
        v=[(a+c*b[u])%mod for a,b in zip(v,steps)]
    expected=[(2,67),(1,23),(1,33),(2,24)]
    assert [valunit(a,p) for a in v]==expected
    Zp=F([0,1],p)
    H=F([0]+[pow(i,-1,p) for i in range(1,lead+1)],p)
    station=H.gcd(Zp.pow_mod(n,H)-1)
    cut=Zp-1
    for r in R:
        cut*=Zp-r
    assert station==cut
    Q,rem=divmod(Zp.pow_mod(n,H*cut)-1,cut)
    assert rem.is_zero()
    extra=n-cut.degree()-Q.degree()
    reg=int(Q.resultant(H))*pow(int(H.leading_coefficient()),extra,p)*pow(-1,H.degree()*extra,p)%p
    assert reg==49
    Y=Z([0,1])
    jets=[Z([reg])]
    for r,a in zip(R,v):
        out=[Z() for _ in range(len(jets)+1)]
        for j,f in enumerate(jets):
            out[j]+=f*a
            out[j+1]+=f*(Y-r)
        jets=out
    scalar=[f[j] for j,f in enumerate(jets)]
    signs,odd,depth,unit,vertices=hsign(scalar,lambda j:jets[j],p)
    assert signs==(-1,1) and odd==(Zp-75)*(Zp-37)
    assert (depth,unit)==(6,51)
    assert [j for j,_,_ in vertices]==[0,2,4]
    E=gcd(p**depth,content(jets[3]))
    assert E==p and E**4!=p**depth
    print("actual mixed-depth 83",expected,signs,odd,depth,unit,vertices,flush=True)


def actual_inert_degree_two():
    p,n,e=19,5**378,206
    P=p**e
    x=F([0,1],p)
    H=F([0]+[pow(i,-1,p) for i in range(1,n//P+1)],p)
    g=x*x+15*x+1
    assert H.gcd(x.pow_mod(n,H)-1)==g
    mod=p*p
    gmod=F([1,15,1],mod)
    y=F([0,1],mod)
    z=y.pow_mod(p*p,gmod)
    total=F([],mod)
    for j in range(1,n//(P//p)+1):
        c=pow(j//p,-1,mod) if j%p==0 else p*pow(j,-1,mod)
        total=(total+c*z.pow_mod((j*pow(p,e-1,5))%5,gmod))%gmod
    assert total==F([17*p,12*p],mod)
    div=(x-1)*g
    Q,R=divmod(x.pow_mod(n,H*div)-1,div)
    assert R.is_zero()
    extra=n-3-Q.degree()
    regular=int(Q.resultant(H))*pow(int(H.leading_coefficient()),extra,p)*pow(-1,extra*H.degree(),p)%p
    assert regular==9
    K,B=scalar_and_jet(Z([1,15,1]),p*Z([17,12]))
    # Factor R times the actual directional contact algebra at its vertices.
    res,odd,depth,unit,vertices=hsign(regular*K,lambda j:regular*B(j),p)
    assert odd==g and (depth,unit)==(2,12) and res==(-1,-1)
    print("actual degree-two orbit",res,odd,depth,unit,vertices,flush=True)


if __name__=='__main__':
    degree25()
    cross_prime_reciprocity_control()
    homogeneous_high_depth()
    actual_heterogeneous()
    actual_inert_degree_two()
