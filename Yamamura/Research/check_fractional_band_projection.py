"""Exact depth-one fractional-edge discriminant lifts. Python 3.12 / FLINT 0.9."""
import argparse
from math import gcd, lcm, prod
from flint import fmpz, fmpz_poly, fmpz_mod_poly_ctx
from sympy import primerange


def divide_coefficients(v, p, ctx):
    a = list(map(int, v.coeffs()))
    assert all(t % p == 0 for t in a)
    return ctx([t // p for t in a])


def ring_power(base, e, one, mul):
    out = one
    while e:
        if e & 1:
            out = mul(out, base)
        base = mul(base, base)
        e >>= 1
    return out


def finite_log(p, g, y, k):
    """Return all coefficients of Λ(Y) modulo Y^k=y, via Z/p²."""
    A = g.context()
    B = fmpz_mod_poly_ctx(p)
    zero, one = A(0), A(1)
    def mul(a, b):
        buf = [zero] * (2*k-1)
        for i in range(k):
            for j in range(k):
                buf[i+j] += a[i]*b[j]
        for i in range(k, 2*k-1):
            buf[i-k] += y*buf[i]
        return [v % g for v in buf[:k]]
    if k == 1:
        return [divide_coefficients(one-y.pow_mod(p,g)-(one-y).pow_mod(p,g),p,B)]
    u = [one] + [zero]*(k-1)
    omY = [one, -one] + [zero]*(k-2)
    out = [-z for z in ring_power(omY,p,u,mul)]
    out[0] += one
    out[p%k] -= y.pow_mod(p//k,g)
    return [divide_coefficients(t%g,p,B) for t in out]

def direct_partial(p, g, r, m):
    ans = g.context()(0)
    for j in range(m, 0, -1):
        ans = ((ans + pow(j, -1, p))*r) % g
    return ans


def partial(p, g, G, R, k, c, m):
    """G is a monic residue-field modulus, g its mod-p² coefficient lift."""
    B = G.context()
    r = B(list(map(int, R.coeffs())))
    base = min(p-1,c*p//k)
    if c == 0:
        ans = B(0)
    else:
        coefficients = finite_log(p,g,R,k)
        ans = B(0)
        for l in range(c):
            i0 = (-l*p)%k
            e0 = (l*p+i0)//k
            ans += (r.pow_mod(e0,G)*coefficients[i0])%G
        ans = (k*ans)%G
    lo, hi = sorted((base,m))
    z = r.pow_mod(lo+1, G)
    correction = B(0)
    for j in range(lo+1,hi+1):
        correction += pow(j,-1,p)*z
        z = (z*r) % G
    return (ans + correction if m >= base else ans - correction) % G

def local(n,p,k=2,c=1,dense=False):
    assert n%2==1 and n%p and n<p*p and 1 < k < p
    b,m = divmod(n,p)
    assert b>0
    A, B = fmpz_mod_poly_ctx(p*p), fmpz_mod_poly_ctx(p)
    x, X = B.gen(), A.gen()
    H = B([0]+[pow(j,-1,p) for j in range(1,b+1)])
    geom = ((x.pow_mod(n,H*(x-1))-1)//(x-1))
    T = H.gcd(geom)
    # Reduce the quotient (1+...+x^(n-1))/T modulo H, even if H shares T.
    D = (x-1)*T
    V = ((x.pow_mod(n,H*D)-1)//D)
    assert V.degree() < H.degree()
    degV = n-1-T.degree()
    unit = (pow(-1,degV*b,p)*pow(int(H.leading_coefficient()),degV,p)
            *int(H.monic().resultant(V))) % p
    assert unit
    pieces = []
    for G,mult in T.factor()[1]:
        assert mult==1
        g = A(list(map(int,G.coeffs())))
        Xn = X.pow_mod(n,g)
        R = X.mul_mod(1-(Xn-1)*pow(n,-1,p*p),g)
        assert R.pow_mod(n,g)==A(1)
        r = B(list(map(int,R.coeffs())))
        w = r.pow_mod(p,G)
        end = partial(p,g,G,R,k,c,m)
        log = finite_log(p,g,R,1)[0]
        if dense:
            assert end == direct_partial(p,G,r,m)
            assert log == direct_partial(p,G,r,p-1)
        W = R.pow_mod(p,g)
        power = A(1)
        poles = A(0)
        geom_w = B(0)
        for j in range(1,b+1):
            geom_w = (geom_w*w+1) % G
            power = power.mul_mod(W,g)
            poles += power*pow(j,-1,p*p)
        u = divide_coefficients((poles+p*(A(1)+A(list(map(int,((geom_w*log+w.pow_mod(b,G)*end)%G).coeffs())))))%g,p,B)
        if dense:
            z=A(0)
            for j in range(n,0,-1):
                cj = (pow(j//p,-1,p*p) if j%p==0 else p*pow(j,-1,p*p))
                z = ((z+cj)*R)%g
            assert (z+p)%g == A(list(map(int,u.coeffs())))*p
        if not u:
            return None, (list(map(int,G.coeffs())),)
        norm = int(G.resultant(u))
        assert norm
        unit = unit*norm % p
        pieces.append((list(map(int,G.coeffs())),list(map(int,u.coeffs())),norm))
    if dense:
        S = B([1]*n)
        assert S//T % H == V
        assert int((S//T).resultant(H))%p == (unit*pow(prod(t[2] for t in pieces),-1,p))%p
    v = T.degree()-(n-1)
    a = (n*pow(-1,n*(n-1)//2,p)*unit)%p
    return (v,a,int(pow(a,(p-1)//2,p)==1)),pieces


def reciprocal_bound(b,a):
    """Norm of two twisted reciprocal polynomials via symmetric product."""
    from sympy import resultant, symbols, Poly
    x,y,z = symbols("x y z")
    L=lcm(*range(1,b+1))
    K=sum(L//j*x**(j-1) for j in range(1,b+1))
    r=b-1
    one=resultant(K, sum(L//j*x**(r-(j-1))*z**(j-1) for j in range(1,b+1)),x)
    R=int(resultant(z**a-1,one,z))
    assert R and abs(R)<=2**(a*r*(4*b+1))
    return R


def strict(n):
    k=n.bit_length()-1
    return 6*(1<<k)<=4*n<7*(1<<k)


def scan(bound):
    w=controls=singular=deep=0
    records={}
    for s in range(5,bound+1,2):
        n=s*s
        if not strict(n):
            continue
        for p in primerange(s+1,min(n,3*s+1)):
            if n%p==0:
                continue
            b,m=divmod(n,p)
            _,k,c=min((abs(m-c*p//k),k,c) for k in range(2,min(13,p)) for c in range(1,k))
            ans,pieces=local(n,p,k,c,dense=(s<=55))
            controls+=s<=55
            if ans is None:
                deep+=1
                continue
            if not pieces:
                continue
            singular+=1
            inert=any(len(t[0])==3 and
                      fmpz_mod_poly_ctx(p).gen().pow_mod(p+1,fmpz_mod_poly_ctx(p)(t[0]))==1
                      for t in pieces)
            key=(inert,c>1 and c<k-1,ans[0]%2,ans[2])
            if key not in records:
                records[key]=(s,p,k,c,ans,pieces)
            w+=(ans[0]%2 or not ans[2])
    print("sample",controls,singular,deep,w)
    for key,record in sorted(records.items()):
        print(key,record)


def arbitrary_controls():
    samples=0
    for p in (7,11,19,31,61,101):
        A,B=fmpz_mod_poly_ctx(p*p),fmpz_mod_poly_ctx(p)
        g=A([1,1,0,1]); G=B([1,1,0,1])
        R=A([2,1,3]); r=B([2,1,3])
        for k in range(1,min(9,p)):
            for c in range(k+1):
                m=min(p-1,c*p//k)
                for t in (m,min(p-1,m+2),max(0,m-3)):
                    assert partial(p,g,G,R,k,c,t)==direct_partial(p,G,r,t)
                    samples+=1
    print("arbitrary quotient rows",samples)


def towers(limit):
    hits=0
    for h in range(4,limit+1):
        d=3**h
        for k in [4,8,10,14,16,20,22,26]:
            for eps in (-1,1):
                p=k*d+eps
                if not fmpz(p).is_prime():
                    continue
                for j in range(1,6):
                    n=d*3**j
                    if (h+j)%2 or not strict(n) or not p<n<p*p:
                        continue
                    c=3**j%k
                    if c<=1 or c>=k-1:
                        continue
                    ans,pieces=local(n,p,k,c)
                    if pieces:
                        hits+=1
                        print("tower",h,k,eps,j,c,p,ans,pieces)
    print("tower singular",hits)

def scalar_log(x,p,k):
    """Independent scalar coefficient implementation via integer Kronecker packing."""
    mm=p*p
    width=2*mm.bit_length()+k.bit_length()+1
    mask=(1<<width)-1
    def mul(a,b):
        aa=sum(t<<(width*i) for i,t in enumerate(a))
        bb=sum(t<<(width*i) for i,t in enumerate(b))
        z=aa*bb
        cv=[(z>>(width*i))&mask for i in range(2*k-1)]+[0]
        return [(cv[i]+x*cv[i+k])%mm for i in range(k)]
    if k==1:
        a=[pow(1-x,p,mm)]
    else:
        a=ring_power([1,mm-1]+[0]*(k-2),p,[1]+[0]*(k-1),mul)
    a=[-t for t in a]
    a[0]+=1
    a[p%k]-=pow(x,p//k,mm)
    a=[t%mm for t in a]
    assert all(t%p==0 for t in a)
    return [t//p for t in a]


def scalar_fraction(r,p,k,c,m):
    base=min(p-1,c*p//k)
    L=scalar_log(r,p,k)
    t=sum(k*L[(-l*p)%k]*pow(r,(l*p+k-1)//k,p) for l in range(c))%p
    lo,hi=sorted((m,base))
    delta=sum(pow(r,j,p)*pow(j,-1,p) for j in range(lo+1,hi+1))
    return (t+(delta if m>=base else -delta))%p


def independently_large():
    for h,k,j,generator,want_u,want_a in [
      (39,14,5,10,56026583244801152690,50256283052244117650),
      (204,32,4,5,
       109304734739130838638321577877491373918727277490573191893697368933085681434705547786041362563329393,
       279545184052131722383028490866015224708409303229418076600993025073142458581875672940615411947776582),
    ]:
        n=3**(h+j); p=k*3**h+1; c=3**j%k
        factors=(2,3,7) if k==14 else (2,3)
        assert p-1 == k*3**h
        # Lucas primality criterion; the factorization of p-1 is complete.
        assert pow(generator,p-1,p)==1
        assert all(gcd(pow(generator,(p-1)//ell,p)-1,p)==1 for ell in factors)
        ans,pieces=local(n,p,k,c)
        assert strict(n) and ans==(2-n,want_a,0)
        assert len(pieces)==1 and len(pieces[0][0])==2 and pieces[0][2]==want_u
        r=(-pieces[0][0][0])%p
        R=r*(1-(pow(r,n,p*p)-1)*pow(n,-1,p*p))%(p*p)
        b,m=divmod(n,p)
        # Reverse the entire finite logarithm, then project the complementary fraction.
        L=scalar_log(r,p,1)[0]
        t=(L+pow(r,p,p)*scalar_fraction(pow(r,-1,p),p,k,k-c,p-1-m))%p
        z=(sum(pow(R,j*p,p*p)*pow(j,-1,p*p) for j in range(1,b+1))+
           p*(1+sum(pow(r,j*p,p) for j in range(b))*L+pow(r,b*p,p)*t))%(p*p)
        assert z==p*want_u
        # Different complementary-resultant algorithm: remove both rational
        # roots of H, invert their factors on the rest, and use S'(r).
        B=fmpz_mod_poly_ctx(p); x=B.gen()
        H=B([0]+[pow(j,-1,p) for j in range(1,b+1)])
        U=H//(x*(x-r))
        assert U(r)!=0 and U(0)!=0 and U(1)!=0
        other=1
        if U.degree()>0:
            rest=(((x.pow_mod(n,U)-1)*((x-1)*(x-r)).inverse_mod(U))%U)
            other=int(U.monic().resultant(rest))
        V0=pow(-r,-1,p)
        Vr=n*pow(r,n-1,p)*pow(r-1,-1,p)%p
        sign=pow(-1,n*(n-1)//2+(n-2)*b,p)
        assert (sign*n*pow(pow(b,-1,p),n-2,p)*V0*Vr*other*want_u)%p == want_a
        if b==2:
            assert r==p-2 and pow(r,n,p)==1 and (3*want_a+n*n*want_u)%p==0
        print("independent Lucas/reverse projection",h,len(str(p)),b,k,c,m-c*p//k,ans)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--bound",type=int,default=155)
    parser.add_argument("--tower",type=int,default=300)
    args=parser.parse_args()
    for b in range(2,10):
        for a in range(1,5):
            reciprocal_bound(b,a)
    arbitrary_controls()
    scan(args.bound)
    towers(args.tower)
    independently_large()


if __name__=="__main__":
    main()
