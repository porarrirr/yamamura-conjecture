#!/usr/bin/env python3
"""Exact witnesses and a support gate for the quadratic descent.

No above-degree prime search. The optional global control computes the
actual quadratic content at 41² without testing a local witness prime.
"""

from argparse import ArgumentParser
from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, primerange, primitive_root


def odd_part(n):
    while n%2==0:
        n//=2
    return n


def dyadic_profile(q):
    F=nmod_poly([1]*q,2)
    f,e=F.factor()[1][0]
    assert e==1 and f.degree()>=2
    Q=nmod_poly([int(a) for a in f],8)
    X=nmod_poly([0,1],8)
    z=X.pow_mod(2**f.degree(),Q)
    assert z.pow_mod(q,Q)==1 and z!=1
    Z=[z.pow_mod(j,Q) for j in range(q)]
    H={j*j%q for j in range(1,q)}
    assert {q-1,2}<=H and 3 not in H
    units=[]
    for C in (sorted(H),sorted(set(range(1,q))-H)):
        a=X**0
        for j in C:
            # x=z^(M/4) merely permutes each quadratic branch.
            b=1+2*(Z[-2*j%q]-Z[2*j%q])+4*(Z[-3*j%q]+Z[-j%q]+Z[j])
            a=a*b%Q
        assert a==5
        units.append(int(a[0]))
    return units


def first_harmonic(p,n):
    P=p
    while P*p<=n:P*=p
    b=n//P
    assert b<p
    return b,nmod_poly([pow(i,-1,p) for i in range(1,b+1)],p)


def teich_divided_digit(p,n,x):
    assert p<n<p*p and pow(x,n,p)==1
    mod=p*p
    z=pow(x,p,mod)
    assert z%p==x and pow(z,n,mod)==1
    val,power=p,1
    for j in range(1,n+1):
        power=power*z%mod
        val=(val+power*(pow(j//p,-1,mod) if j%p==0 else p*pow(j,-1,mod)))%mod
    assert val%p==0 and val!=0
    return z,val//p


def exact_below(q,expected_count,p0,x0,lift,digit):
    n=q*q; odd=odd_part(q-1); M=1<<(n.bit_length()-1)
    assert isprime(q) and q%24==17 and 6*M<=4*n<7*M
    assert dyadic_profile(q)==[5,5]
    eligible=0
    contacts=[]
    for p in primerange(3,n+1):
        if p==q or p%8 not in (3,5) or pow(p,odd,q)!=1:
            continue
        f=next(j for j in range(1,odd+1) if pow(p,j,q)==1)
        b,H=first_harmonic(p,n)
        if b-1<f:continue
        eligible+=1
        X=nmod_poly([0,1],p)
        G=H.gcd(X.pow_mod(n,H)-1)
        if G(1)==0:
            G//=X-1
        if G.degree()>0:
            contacts.append((p,G))
    assert eligible==expected_count
    assert contacts==[(p0,nmod_poly([-x0,1],p0))]
    assert teich_divided_digit(p0,n,x0)==(lift,digit)
    print(q,"eligible below-degree gcds",eligible,"sole contact",p0,x0,
          "divided digit",digit,flush=True)


def common_denominator(n):
    L=fmpz(1)
    for p in primerange(2,n+1):
        P=p
        while P*p<=n:P*=p
        L*=P
    return L


def folded(n,q,constant=1):
    L=common_denominator(n)
    a=[fmpz(0)]*q
    a[0]=L*constant
    for j in range(1,n+1):
        a[j%q]+=L//j
    return a


def gate(q=113):
    """Exact all-prime quadratic-pencil and two-moment gcds."""
    phi=fmpz_poly([1]*q)
    alpha=int(primitive_root(q))
    sigma=alpha*alpha%q

    def twist(f,r):
        buf=[fmpz(0)]*q
        for i,c in enumerate(f):buf[i*r%q]=c
        return fmpz_poly(buf)%phi

    def mul(f,g):
        c=[fmpz(0)]*q
        for i,a in enumerate(f*g):c[i%q]+=a
        off=c[-1]
        return fmpz_poly([a-off for a in c[:-1]])

    def segment(f,k,rotation):
        if k==1:return f
        t=segment(f,k//2,rotation)
        y=mul(t,twist(t,pow(rotation,k//2,q)))
        return mul(y,twist(f,pow(rotation,k-1,q))) if k%2 else y

    ans=[]
    rows=(("lower",folded(q*q,q)),("short row",folded(q,q,q)))
    for label,A in rows:
        p=segment(fmpz_poly(A)%phi,(q-1)//2,sigma)
        conj=twist(p,alpha)
        T=(p+conj)%phi
        N=mul(p,conj)
        assert T.degree()<=0 and N.degree()<=0
        assert N[0].gcd(T[0])==1
        if label=="short row":assert N[0]==phi.resultant(fmpz_poly(A))
        print(label,"norm/trace bits",N[0].bit_length(),T[0].bit_length(),
              "pencil gcd 1",flush=True)
        ans.append(N[0])
    assert ans[0].gcd(ans[1])==227
    print("cross support gcd 227",flush=True)

    odd=odd_part(q-1)
    r=pow(alpha,(q-1)//odd,q)
    for label,A in rows:
        values=[]
        for j in (0,1):
            f=fmpz_poly([A[(k-j)%q] for k in range(q)])%phi
            T=sum((twist(f,pow(r,l,q)) for l in range(odd)),fmpz_poly([]))%phi
            N=segment(T,(q-1)//odd,alpha)
            assert N.degree()<=0
            values.append(N[0])
        assert values[0].gcd(values[1])==1
        print(label,"order-seven moment gcd 1",flush=True)


def square_compatible_pair():
    q,p=953,1907
    n=q*q
    M=1<<(n.bit_length()-1)
    assert isprime(q) and isprime(p) and q%24==17 and p%8==3
    assert 6*M<=4*n<7*M
    eligible=[0,0]
    contacts=[]
    for ell in primerange(3,n+1):
        if ell==q or ell%8 not in (3,5,7) or pow(ell,119,q)!=1:continue
        f=next(v for v in (1,7,17,119) if pow(ell,v,q)==1)
        b,h=first_harmonic(ell,n)
        if b-1<f:continue
        eligible[int(ell%8==5)]+=1
        X=nmod_poly([0,1],ell)
        G=h.gcd(X.pow_mod(n,h)-1)
        if G(1)==0:G//=X-1
        if G.degree()>0:contacts.append((ell,G))
    assert eligible==[129,78]
    X=nmod_poly([0,1],p)
    roots=(1461,1094)
    C=(X-roots[0])*(X-roots[1])
    assert contacts==[(p,C)]
    assert isprime(q) and int(primitive_root(p))==2
    labels=(699,384)
    assert all(pow(4,a,p)==x for a,x in zip(labels,roots))
    assert [pow(a,(q-1)//2,q) for a in labels]==[1,q-1]
    assert [teich_divided_digit(p,n,x) for x in roots]==[(1542317,551),(2255168,404)]

    b,K=first_harmonic(p,n)
    H=X*K
    D=(X-1)*C
    # Divide the modular remainder by D before the small resultant:
    # this preserves the quotient of S_n by the two singular factors.
    R,rem=divmod(X.pow_mod(n,D*H)-1,D)
    assert rem==0
    regular=pow(int(H[b]),n-3-R.degree(),p)*int(H.resultant(R))%p
    assert regular==1662
    unit=regular*551*404%p
    assert unit==313 and 816**2%p==unit
    assert pow(-551*404%p,(p-1)//2,p)==p-1
    assert pow(-551*404*int(C(1))%p,(p-1)//2,p)==1
    # Independent one-place witness at the same degree. The p^4-scaled
    # polynomial modulo 19 is the Frobenius power of the short H_6.
    p1=19
    b1,K1=first_harmonic(p1,n)
    assert b1==6 and p1**4==130321<=n<p1**5
    Y=nmod_poly([0,1],p1)
    H1=Y*K1
    rem1=(Y.pow_mod(n,(Y-1)*H1)-1)//(Y-1)
    unit1=pow(int(H1[b1]),n-1-rem1.degree(),p1)*int(H1.resultant(rem1))%p1
    assert unit1==12 and pow(unit1,(p1-1)//2,p1)==p1-1
    print("953²: independent full rational nonsquare unit at 19:",unit1,flush=True)
    print("953²: two opposite branches at 1907, full p-adic square, Hasse (-,+);",
          "129 + 78 eligible below-degree gcds, no other contact at p≡3,5,7 mod 8",flush=True)


def global_content_41():
    q=41
    n=q*q
    a=folded(n,n)

    def cyclo_ops(k):
        d=q**k
        h=d//q
        phi=fmpz_poly([int(j%h==0) for j in range(d-h+1)])

        def twist(x,u):
            y=[fmpz(0)]*d
            for i,c in enumerate(x): y[i*u%d]=c
            return fmpz_poly(y)%phi

        def mul(x,y):
            z=[fmpz(0)]*d
            for i,c in enumerate(x*y): z[i%d]+=c
            return fmpz_poly([z[i]-z[d-h+i%h] for i in range(d-h)])

        def norm_segment(x,c,u):
            if c==1:return x
            v=norm_segment(x,c//2,u)
            w=mul(v,twist(v,pow(u,c//2,d)))
            return mul(w,twist(x,pow(u,c-1,d))) if c%2 else w

        return phi,mul,norm_segment

    Phi2,_,top=cyclo_ops(2)
    A=fmpz_poly(a)%Phi2
    B=top(A,q,1+q)
    # The kernel of restriction to K_q has order q. Its norm lies in X^q.
    assert all(not c for i,c in enumerate(B) if i%q)
    Phi1,mul,norm1=cyclo_ops(1)
    U=fmpz_poly([B[j] for j in range(0,len(B),q)])%Phi1
    L=fmpz_poly([sum(a[i] for i in range(j,n,q)) for j in range(q)])%Phi1
    alpha=int(primitive_root(q))
    h=(q-1)//2
    D=mul(norm1(U,h,alpha*alpha%q),norm1(L,h,alpha*alpha%q))
    squares={i*i%q for i in range(1,q)}
    b,c=D[1],D[alpha]
    assert all(D[i]==(b if i in squares else c) for i in range(1,q))
    # Quadratic periods eta±=(-1±sqrt(q))/2.
    t2,v2=2*D[0]-b-c,b-c
    assert t2%2==v2%2==0
    t,v=t2//2,v2//2
    assert t.gcd(v)==1
    # Independent resultant checks of normalization and conductor extraction;
    # these are not used to test a local nonsquare.
    for p in (101,103,107):
        def modpoly(F):
            return nmod_poly([int(c%p) for c in F],p)
        W=modpoly(Phi1).resultant(modpoly(L))*modpoly(Phi2).resultant(modpoly(A))
        assert W%p==(t*t-q*v*v)%p
    assert (t.bit_length(),v.bit_length())==(2048003,2048001)
    print("41²: exact full quadratic scalar content 1, not 5 mod 8",flush=True)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--gate",action="store_true")
    parser.add_argument("--global-41",action="store_true")
    args=parser.parse_args()
    exact_below(41,5,83,70,2560,15)
    exact_below(113,10,227,136,24198,105)
    exact_below(233,17,467,256,5393,26)
    if args.gate:
        gate()
        square_compatible_pair()
    if args.global_41:global_content_41()
