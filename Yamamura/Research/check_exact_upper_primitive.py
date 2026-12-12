"""Unreduced CM upper and lower projections, adapting #671 and #721."""
from argparse import ArgumentParser
from math import lcm
from resource import getrusage, RUSAGE_SELF
from time import monotonic

from flint import fmpz, fmpz_poly, nmod_poly
from sympy import isprime, primitive_root


def operations(q, k, modulus=None, block=2048):
    n, step = q**k, q**(k-1)
    d = n-step
    m = fmpz(modulus) if modulus is not None else None
    half = m//2 if m is not None else None

    def centered(x):
        return (x+half)%m-half if m is not None else x

    def fold(coeffs):
        full = [fmpz(0)] * n
        for j,v in enumerate(coeffs):
            full[j%n] += v
        return finish(full)

    def finish(full):
        return fmpz_poly([centered(full[i]-full[d+i%step]) for i in range(d)])

    def multiply(a,b):
        length=max(len(a),len(b))
        if length<=block:
            return fold(a*b)
        # Bound the operand sizes of every polynomial convolution. Fold one
        # product at a time, without materializing the total linear product.
        A,B=([fmpz_poly([v[j] for j in range(i,min(len(v),i+block))])
              for i in range(0,len(v),block)] for v in (a,b))
        full = [fmpz(0)] * n
        for i,u in enumerate(A):
            for j,v in enumerate(B):
                w=u*v
                start=block*(i+j)
                for t,c in enumerate(w):
                    full[(start+t)%n]+=c
        return finish(full)

    def twist(a,s):
        full=[fmpz(0)]*n
        for i,c in enumerate(a):
            full[i*s%n]=c
        return finish(full)

    def segment(a,r,s):
        if r==1:
            return a
        x=segment(a,r//2,s)
        p=multiply(x,twist(x,pow(s,r//2,n)))
        return multiply(p,twist(a,pow(s,r-1,n))) if r%2 else p

    return fold,segment,multiply,twist


def xy(poly,q,g):
    a,b,c=poly[0],poly[1],poly[g]
    squares={i*i%q for i in range(1,q)}
    assert all(poly[j]==(b if j in squares else c) for j in range(1,q))
    return a-b,b-c


def top(q,block,small_block,diag=False,save=None):
    assert isprime(q) and q>=5
    start=monotonic()
    n=q*q
    h=(q-1)//2
    L=fmpz(lcm(*range(1,n+1)))
    c=[L+L//n]+[L//j for j in range(1,n)]
    fold,orbit,mul,twist=operations(q,2,block=block)
    A=fold(c)
    u=pow(q+1,h,n)
    B=orbit(A,h,q+1)
    C=twist(mul(B,twist(A,u)),u)
    print(q,"half products",f"{monotonic()-start:.2f}s",
          f"peak {getrusage(RUSAGE_SELF).ru_maxrss} KiB",flush=True)
    Y=fmpz_poly([0,1])
    row=fmpz_poly([])
    for j in range(q):
        R=fmpz_poly([B[i] for i in range(j,len(B),q)])
        S=fmpz_poly([C[i] for i in range((-j)%q,len(C),q)])
        product=R*S
        row+=product if not j else Y*product
    del B,C,R,S,product,A
    print(q,"carry row",f"{monotonic()-start:.2f}s",
          f"peak {getrusage(RUSAGE_SELF).ru_maxrss} KiB",flush=True)
    fold,orbit,mul,twist=operations(q,1,block=small_block)
    generator=int(primitive_root(q))
    low=fold(row)
    rotation=generator*generator%q
    if diag:
        # In the final quadratic projection, reduction modulo Phi_q
        # subtracts one common offset from every cyclic coefficient.
        # Only the three indicated diagonals are needed for coordinates.
        k=h//2
        P=orbit(low,k,rotation)
        step=pow(rotation,k,q)
        Q=mul(P,twist(low,step)) if h%2 else P
        Q=twist(Q,step)
        def coefficient(j):
            return sum((P[i]*Q[(j-i)%q] for i in range(q)),fmpz(0))
        z,a,b=map(coefficient,(0,1,generator))
        beta=(z-a,a-b)
    else:
        beta=xy(orbit(low,h,rotation),q,generator)
    a,b=beta
    print(q,"quadratic coordinates complete",a.bit_length(),b.bit_length(),
          f"{monotonic()-start:.2f}s",flush=True)
    if save is not None:
        # Save in hexadecimal before the terminal tests, so a stopped
        # run need not re-form the relative norm.
        with open(save,"w") as out:
            out.write(str(q)+"\n"+hex(int(a))+"\n"+hex(int(b))+"\n")
    coefficient_content=a.gcd(b)
    D=q if q%4==1 else -q
    W=a*(a+b)-((D-1)//4)*b*b
    Phi=fmpz_poly([int(i%q==0) for i in range(n-q+1)])
    for p in (97,101,103,1009,65537):
        F=nmod_poly([int(t%p) for t in c],p)
        P=nmod_poly([int(t) for t in Phi],p)
        assert int(P.resultant(F%P))==W%p
    if q<=7:
        assert Phi.resultant(fmpz_poly(c)%Phi)==W
    print(q,"exact upper content",coefficient_content,"coordinates",
          a.bit_length(),b.bit_length(),"norm bits",W.bit_length(),
          f"{monotonic()-start:.2f}s",
          f"peak {getrusage(RUSAGE_SELF).ru_maxrss} KiB",flush=True)
    return coefficient_content


def period_half_cap(q, d, g, beta):
    """Finish the CM cap in d coordinates instead of q−1."""
    cosets=[[] for _ in range(d)]
    x=1
    for j in range(q-1):
        cosets[j%d].append(x)
        x=x*g%q
    reps=[C[0] for C in cosets]
    tensor=[]
    for C in cosets:
        block=[]
        for D in cosets:
            table=[0]*q
            for x in C:
                for y in D:
                    table[(x+y)%q]+=1
            block.append([table[r]-table[0] for r in reps])
        tensor.append(block)

    def multiply(x,y):
        out=[fmpz(0)]*d
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                w=a*b
                for k,c in enumerate(tensor[i][j]):
                    if c:
                        out[k]+=c*w
        return out

    def rotate(x,r):
        return [x[(i-r)%d] for i in range(d)]

    def orbit(a,m):
        if m==1:
            return a
        x=orbit(a,m//2)
        B=multiply(x,rotate(x,m//2))
        return multiply(B,rotate(a,m-1)) if m%2 else B

    vec=[beta[r]-beta[0] for r in reps]
    dual=rotate(vec,d//2)
    assert all(beta[r]-beta[0]==v for C,v in zip(cosets,vec) for r in C)
    A=orbit([a+b for a,b in zip(vec,dual)],d//2)
    B=orbit([a-b for a,b in zip(vec,dual)],d//2)
    assert all(x==A[0] for x in A)
    assert all(x==(-1)**i*B[0] for i,x in enumerate(B))
    return A[0].gcd(B[0])


def lower_even_cap(q, block, half=False, period=False):
    """A sufficient all-prime inverse-support cap in the CM 2-power quotient."""
    assert isprime(q) and q>=5
    start=monotonic()
    n=q*q
    degree=(q-1)&-(q-1)
    L=fmpz(lcm(*range(1,n+1)))
    c=[L+L//n]+[L//j for j in range(1,n)]
    fold,orbit,_,twist=operations(q,1,block=block)
    a=fold(c)
    g=int(primitive_root(q))
    beta=orbit(a,(q-1)//degree,pow(g,degree,q))
    gamma=twist(beta,q-1)
    if half or period:
        if period:
            cap=period_half_cap(q,degree,g,beta)
        else:
            T=orbit(beta+gamma,degree//2,g)
            J=orbit(beta-gamma,degree//2,g)
            assert T.degree()<=0 and twist(J,g)==-J
            u,v=xy(J,q,g)
            assert 2*u==-v
            cap=T[0].gcd(v//2)
        for p in (2,q):
            if cap:
                while cap%p==0:cap//=p
    else:
        N=orbit(beta,degree,g)
        assert N.degree()<=0
        if q<=113:
            assert N[0]==fmpz_poly([1]*q).resultant(a)
        others=[]
        for h in (beta+gamma,beta-gamma):
            hnorm=orbit(h,degree,g)
            assert hnorm.degree()<=0
            others.append(hnorm[0])
        cap=N[0].gcd(others[0]).gcd(others[1])
    print(q,"CM degree",degree,"lower inverse support cap",cap,
          f"{monotonic()-start:.2f}s",flush=True)
    return cap


def lower_odd_cap(q, block):
    """Two moment norms, when the odd group order is prime."""
    assert isprime(q) and q>=5
    n=q*q
    degree=(q-1)&-(q-1)
    odd=(q-1)//degree
    assert isprime(odd)
    L=fmpz(lcm(*range(1,n+1)))
    c=[L+L//n]+[L//j for j in range(1,n)]
    fold,orbit,_,twist=operations(q,1,block=block)
    a=fold(c)
    g=int(primitive_root(q))
    shifts=[pow(g,degree*i,q) for i in range(odd)]
    vals=[]
    for j in range(2 if q!=83 else 3):
        v=fold(fmpz_poly([0]*j+[1])*a)
        row=fold(sum((twist(v,u) for u in shifts),fmpz_poly([])))
        N=orbit(row,degree,g)
        assert N.degree()<=0
        vals.append(N[0])
    cap=vals[0].gcd(vals[1])
    print(q,"odd group order",odd,"lower moment cap",cap,flush=True)
    if q==83 and cap==3:
        # The rational norm cap can retain different primes above the same
        # p. The only candidate here is excluded directly.
        K=nmod_poly([1]*q,3)
        a3=nmod_poly([int(x%3) for x in a],3)
        assert a3.gcd(K).degree()==0
        cap=1
    return cap


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("q",type=int,nargs="*",default=[5,7,29])
    parser.add_argument("--block",type=int,default=2048)
    parser.add_argument("--small-block",type=int,default=16)
    parser.add_argument("--lower-even",action="store_true")
    parser.add_argument("--lower-odd",action="store_true")
    parser.add_argument("--half",action="store_true")
    parser.add_argument("--diag",action="store_true")
    parser.add_argument("--period",action="store_true")
    parser.add_argument("--save-coordinates")
    args=parser.parse_args()
    if args.save_coordinates is not None:
        assert len(args.q)==1 and not(args.lower_even or args.lower_odd)
    for q in args.q:
        if args.lower_even:
            assert lower_even_cap(q,args.block,args.half,args.period)==1
        elif args.lower_odd:
            result=lower_odd_cap(q,args.block)
            assert result>0 and result&(result-1)==0
        else:
            assert top(q,args.block,args.small_block,args.diag,args.save_coordinates)==1
