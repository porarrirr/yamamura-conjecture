#!/usr/bin/env python3
"""Compact row support and lower/upper intersection at 953 squared."""
from time import perf_counter
from flint import fmpz,fmpz_poly,fmpz_mod_ctx,fmpz_mod_poly_ctx,nmod_poly
from sympy import primerange, isprime, primitive_root


def lcm_prefix(n):
    L=fmpz(1)
    for p in map(int,primerange(2,n+1)):
        e=p
        while e*p<=n:
            e*=p
        L*=e
    return L


def coefficient_row(n,q,c):
    L=lcm_prefix(n)
    P=[fmpz(0)]*q
    P[0]=c*L
    for j in range(1,n+1):
        P[j%q]+=L//j
    return P


def cofactor_num(row,W):
    """Exact signed lift of W*Tr(1/B), W*Tr(X/B)."""
    q=len(row)
    target=(2*(q-1)*sum(row)**(q-2)).bit_length()+1
    seed=[0]*q
    seed[-((1<<(q.bit_length()-1)))%q]=1
    k=1
    while k<target:
        k=min(2*k,target)
        M=fmpz(1)<<k
        ctx=fmpz_mod_poly_ctx(M)
        X=ctx([0,1])
        rel=X**q-1
        old=ctx(seed)
        err=1-ctx(row).mul_mod(old,rel)
        if k==target:
            u=[fmpz(int(old[i])) for i in range(q)]
            v=[fmpz(int(err[i])) for i in range(q)]
            total=sum(u,fmpz(0))*(1+sum(v,fmpz(0)))
            def get(j):
                coeff=u[j]+sum((u[(j-i)%q]*v[i] for i in range(q)),fmpz(0))
                z=W*(q*coeff-total)%M
                return z if z<M//2 else z-M
            return get(0),get(q-1)
        seed=[int(c) for c in old+old.mul_mod(err,rel)]
        print("inverse lift bits",k,flush=True)
    raise AssertionError("unreachable")


def rotate(poly,g,q):
    arr=[fmpz(0)]*q
    for j,a in enumerate(poly):
        arr[j*g%q]=a
    v=arr[-1]
    return fmpz_poly([x-v for x in arr[:-1]])


def fold_mul(A,B,q):
    c=[fmpz(0)]*q
    for j,x in enumerate(A*B):
        c[j%q]+=x
    return fmpz_poly([x-c[-1] for x in c[:-1]])


def conjugate_product(A,g,k,q):
    if k==1:
        return A
    V=conjugate_product(A,g,k//2,q)
    U=fold_mul(V,rotate(V,pow(g,k//2,q),q),q)
    if k%2:
        U=fold_mul(U,rotate(A,pow(g,k-1,q),q),q)
    return U


def trace_support(row,h):
    q=len(row)
    g=int(primitive_root(q))
    k=(q-1)//h
    for j in range(4):
        group=[pow(g,k*i,q) for i in range(h)]
        T=[fmpz(0)]*q
        T[0]=h*row[-j%q]
        for i in range(k):
            s=pow(g,i,q)
            cos=[s*u%q for u in group]
            a=sum((row[(v-j)%q] for v in cos),fmpz(0))
            for v in cos:T[v]=a
        poly=fmpz_poly([a-T[-1] for a in T[:-1]])
        N=conjugate_product(poly,g,k,q)
        assert N.degree()<=0
        G=(G.gcd(N[0]) if j else abs(N[0]))
        print("order",h,"row trace",j,N[0].bit_length(),"gcd",
              G if G.bit_length()<1000 else f"{G.bit_length()} bits",flush=True)
        if G in (1,2,4,8,16):
            break
    return G


def block_eval(row,ctx,R):
    from math import isqrt
    m=isqrt(len(row))+1
    powers=[ctx(1)]
    for _ in range(m):
        powers.append(powers[-1]*R)
    ip=[fmpz(int(x)) for x in powers[:-1]]
    step=powers[m]
    ans=ctx(0)
    for lo in reversed(range(0,len(row),m)):
        small=sum((x*y for x,y in zip(row[lo:lo+m],ip)),fmpz(0))
        ans=ans*step+ctx(small)
    return ans


def chirp_support(row,W,R,M=None):
    q=len(row)
    M=W if M is None else M
    r=fmpz_mod_ctx(M)
    R=r(int(R))
    ctx=fmpz_mod_poly_ctx(M)
    X=ctx([0,1])
    powers=[r(1)]
    for j in range(1,q):
        powers.append(powers[-1]*R)
    half=pow(2,-1,q)
    chirp=ctx([int(powers[-half*k*k%q]) for k in range(q)])
    adj=ctx([int(r(b)*powers[half*j*j%q]) for j,b in enumerate(row)])
    y=adj.mul_mod(chirp,X**q-1)
    product=r(1)
    for i in range(1,q):
        value=r(int(y[i]))*powers[half*i*i%q]
        if i in (1,53):
            expected=block_eval(row,r,powers[i])
            assert expected==value
        product*=value
    return W.gcd(fmpz(int(product)))


def next_upper_row(q):
    from math import lcm
    den=[1+q*k for k in range(q)]
    L=fmpz(lcm(*den))
    return [L//d for d in den]


def run(q,cross,verify_norm=False):
    t=perf_counter()
    row=coefficient_row(q,q,q)
    phi=fmpz_poly([1]*q)
    W=phi.resultant(fmpz_poly(row))
    assert W>0 and W%2==1
    if verify_norm:
        N=conjugate_product(rotate(fmpz_poly(row),1,q),int(primitive_root(q)),q-1,q)
        assert N.degree()==0 and N[0]==W
    print("row norm bits",W.bit_length(),"elapsed",round(perf_counter()-t,2),flush=True)
    gr=trace_support(row,17)
    J,JX=cofactor_num(row,W)
    exc=W.gcd(J)
    assert exc==1907
    assert nmod_poly([1]*q,1907).gcd(nmod_poly([int(a)%1907 for a in row],1907))==nmod_poly([285,859,1],1907)
    print("row collision gcd",exc if exc.bit_length()<2000 else f"{exc.bit_length()} bits",
          "elapsed",round(perf_counter()-t,2),flush=True)
    S=W
    lost=S.gcd(exc)
    while lost!=1:
        S//=lost
        lost=S.gcd(exc)
    assert S>1 and S.gcd(J)==1
    print('starting cofactor inverse',flush=True)
    ri=(JX*pow(J,-1,S))%S
    print('computed cofactor inverse',round(perf_counter()-t,2),flush=True)
    assert pow(ri,q,S)==1 and (1-ri).gcd(S)==1
    print('root-order congruence verified',round(perf_counter()-t,2),flush=True)
    # Use a known composite modulus at the large polynomial stage.
    # Odd lifting preserves R^q=1 modulo 2S; computed values are read modulo S.
    ctx=fmpz_mod_ctx(2*S)
    R=ctx(ri if ri%2 else ri+S)
    assert fmpz(int(block_eval(row,ctx,R)))%S==0
    print("row root coordinate verified, saturated removed bits",
          (W//S).bit_length(),"elapsed",round(perf_counter()-t,2),flush=True)
    row1=block_eval(next_upper_row(q),ctx,R)
    g1=S.gcd(fmpz(int(row1)))
    assert g1==1
    print("next upper row gcd",g1,"elapsed",round(perf_counter()-t,2),flush=True)
    if not cross:
        return gr,exc,None,g1
    lower=coefficient_row(q*q,q,1)
    print("lower coefficients constructed elapsed",round(perf_counter()-t,2),flush=True)
    G=chirp_support(lower,S,R,2*S)
    assert G==1
    print("cross gcd on complement",G if G.bit_length()<2000 else f"{G.bit_length()} bits",
          "elapsed",round(perf_counter()-t,2),flush=True)
    return gr,exc,G,g1


def compatibility_controls():
    q=953
    n=q*q
    lab={pow(3,j,q):j%7 for j in range(q-1)}
    for p,R,cls in ((945377,107540,1),(916787,130334,3),
                    (994933,251134,5),(928223,883404,7)):
        assert isprime(p) and p>n and p%q==1 and p%n!=1 and p%8==cls
        assert R!=1 and pow(R,q,p)==1
        E=[0]*7
        x=1
        for a in range(1,q):
            x=x*R%p
            E[lab[a]]=(E[lab[a]]+x)%p
        B=[(-3+2*E[(i+3)%7]-2*E[(i+4)%7]+E[(i+5)%7])%p for i in range(7)]
        assert all(B)
        bits=[int(pow(B[(i+4)%7]*pow(B[(i+6)%7],-1,p)%p,(p-1)//2,p)==p-1)
              for i in range(7)]
        assert any(bits) and sum(bits)%2==0
        inv=[0]*(n+1)
        inv[1]=1
        for j in range(2,n+1):
            inv[j]=(p-(p//j)*inv[p%j])%p
        row=[0]*q
        row[0]=1
        for j in range(1,n+1):
            row[j%q]=(row[j%q]+inv[j])%p
        assert nmod_poly([1]*q,p).gcd(nmod_poly(row,p)).degree()==0
        print("probe compatibility, no contact",cls,p,bits,flush=True)


def direct_cross_controls():
    for q,target in ((29,1),(41,83)):
        B=coefficient_row(q,q,q)
        A=coefficient_row(q*q,q,1)
        phi=fmpz_poly([1]*q)
        W=phi.resultant(fmpz_poly(B))
        J,JX=cofactor_num(B,W)
        assert W.gcd(J)==1
        ctx=fmpz_mod_ctx(W)
        R=ctx(JX)/ctx(J)
        assert R**q==1 and fmpz(1-int(R)).gcd(W)==1
        g=chirp_support(A,W,R)
        assert g==W.gcd(phi.resultant(fmpz_poly(A)))==target
        print("small direct cross control",q,g,flush=True)


def synthetic_joint_control():
    # Actual cyclotomic residues, but assigned valuation/leading-unit data,
    # NOT asserted zeros of the constant-one harmonic polynomial.
    q=953
    p=10898509
    R=7005553
    assert isprime(p) and p%(q*q)==1 and p%8==5 and R!=1 and pow(R,q,p)==1
    label={pow(3,i,q):i%14 for i in range(q-1)}
    v=[1]
    for _ in range(1,q):
        v.append(v[-1]*R%p)
    eta=[sum(v[a] for a in range(1,q) if label[a]%7==i)%p for i in range(7)]
    beta=[(-3+2*eta[(i+3)%7]-2*eta[(i+4)%7]+eta[(i+5)%7])%p for i in range(7)]
    bit=lambda u: int(pow(u%p,(p-1)//2,p)==p-1)
    mark=[bit(beta[(i+4)%7]*pow(beta[(i+6)%7],-1,p)) for i in range(7)]
    a,b=1,3
    assert (label[a],label[b])==(0,1)
    assert v[a]==7005553 and v[b]==9623731
    assert bit(-1)==0 and bit(2)==1
    assert bit((1-v[a])*(1-v[b]))==1
    assert (mark[0]^mark[1],mark[6]^mark[0])==(1,0)
    # A cyclic unit word constant within each quadratic row.
    # It matches all pairwise translated critical-value Hilbert symbols.
    m=q-1
    u=[i%2 for i in range(m)]
    e=[int(i in (0,1)) for i in range(m)]
    assert sum(u)%2==0 and sum(u[1::2])%2==0
    assert all(sum(e[i]*u[(i+k)%m]+u[i]*e[(i+k)%m] for i in range(m))%2==0
               for k in range(m))
    # All upper values are square units, so upper and mixed words are zero.
    assert (bit(1*2),bit(1*2*(1-v[a])*(1-v[b])))==(1,0)
    n=q*q
    iv=[0]*(n+1)
    iv[0]=iv[1]=1
    for j in range(2,n+1):
        iv[j]=(p-(p//j)*iv[p%j])%p
    X=nmod_poly([0,1],p)
    assert nmod_poly(iv,p).gcd(X**n-1).degree()==0
    print("synthetic joint compatibility",p,"rows",(0,1),"mark",mark,
          "actual full contact gcd 1",flush=True)


def all_uniformizer_words_rank():
    q,m=953,476
    n=q*q
    target=(1<<m)|sum(1<<j for j in range(1,m,2))
    mask=(1<<m)-1
    ex=[pow(3,j,q) for j in range(m)]
    basis={}
    for p,r in ((10898509,7005553),(58125377,38333220),(65391049,27450685)):
        assert isprime(p) and p%n==1 and p%4==1 and r!=1 and pow(r,q,p)==1
        assert all(pow(r,a,p)!=1 for a in ex)
        u=sum(int(pow((1-pow(r,a,p))%p,(p-1)//2,p)==p-1)<<j
              for j,a in enumerate(ex))
        e=int(pow(2,(p-1)//2,p)==p-1)<<m
        for _ in range(m):
            v=u|e
            while v:
                j=v.bit_length()-1
                if j not in basis:
                    basis[j]=v
                    break
                v^=basis[j]
            u=((u<<1)&mask)|(u>>(m-1))
    v=target
    while v:
        v^=basis[v.bit_length()-1]
    assert len(basis)==477
    # The next two congruences are the ramified and plus-unit inputs
    # to the conductor-q and conductor-q² sign tests.
    k=1
    for p in map(int,primerange(2,n+1)):
        if p==q:
            continue
        P=p
        while P*p<=n:
            P*=p
        k=k*P%q
    assert k==568 and pow(k,(q-1)//2,q)==1
    assert pow(2,(q-1)//2,q)==1
    print("uniformizer word rank",len(basis),"contains alternating word with nonsquare 2",flush=True)


if __name__=="__main__":
    import sys
    compatibility_controls()
    synthetic_joint_control()
    all_uniformizer_words_rank()
    direct_cross_controls()
    t=run(953,"--cross" in sys.argv,"--verify-norm" in sys.argv)
    assert t[0]==1
    print(t)
