"""Exact norm-one chord quotient tests for the actual truncated logarithm."""
from argparse import ArgumentParser
from itertools import count
from flint import nmod_poly
from sympy import isprime, primerange


def lucas(u, n, mod):
    """C_n(u), where C_n(X+1/X)=X^n+X^(-n)."""
    a, b = 2, u % mod
    for k in bin(n)[2:]:
        c = (a*a-2) % mod
        d = (a*b-u) % mod
        e = (b*b-2) % mod
        a, b = (c, d) if k == "0" else (d, e)
    return a


def qferm(a, p):
    return (pow(a, p-1, p*p)-1)//p


def signed_half(a, p):
    t = pow(a, (p-1)//2, p**3)
    if t % p == p-1:
        t = (-t) % p**3
    assert t % p == 1
    return (t-1)//p


def chi(a, p):
    return {0: 0, 1: 1, p-1: -1}[pow(a, (p-1)//2, p)]


def coords(t, cs, mod):
    """Polynomial at X in the basis 1,X of X²-tX+1."""
    a, b = 0, 0
    for c in reversed(cs):
        a, b = (c-b) % mod, (a+t*b) % mod
    return a, b


def reciprocal_row(u, p):
    U = lucas(u, p, p*p)
    A, B = qferm(2-U,p), qferm(2+U,p)
    half = (p+1)//2
    s, d = (3-half*(A+B)) % p, (half*(A-B)) % p
    # Independent first trace, with NO lift of either scalar chord.
    g = (pow(2-u, p, p*p)+pow(2+u, p, p*p)-4) % (p*p)
    assert g % p == 0 and (2*s+u*d-6+half*(g//p)) % p == 0
    return s,d,(s*s+u*s*d+d*d) % p


def coefficients(n, mod):
    return [1]+[pow(k,-1,mod) for k in range(1,n+1)]


def deep(n,p,u):
    t0 = (u*u-2) % p
    for h in count(2):
        mod = p**h
        t = lucas(t0,p**(h-1),mod)
        A,B = coords(t,coefficients(n,mod),mod)
        power = p**(h-1)
        assert A % power == B % power == 0
        if h == 2:
            # Weighted second trace: compare the rank-two harmonic evaluation
            # with the scalar Teichmuller chords and the shuffle correction.
            U = lucas(u,p*p,p**3)
            em,ep = signed_half(2-U,p),signed_half(2+U,p)
            w = (U*(1+pow(n,-1,p*p))-(U-2)*em-(U+2)*ep) % (p*p)
            assert w % p == 0
            want = (w//p + 9*u*pow(4,-1,p)) % p
            # Tr(y)=u, Tr(y*x)=Tr(y^3)=u³-3u.
            assert ((A//p)*u+(B//p)*(u**3-3*u)) % p == want
        if A or B:
            a,b = A//power,B//power
            return h-1,(a*a+t0*a*b+b*b)%p,(a,b)


def edge(n,p,fullhorner=False):
    assert p == 2*n-1 and n%2 and isprime(p)
    coeffs = coefficients(n,p)
    f = nmod_poly(coeffs,p)
    critical = nmod_poly([1]*n,p)
    g = f.gcd(critical)
    independent_unit = int((critical//g).resultant(f))
    unit=shift_unit=1
    count_pairs=0
    hits=[]
    for u in range(1,(p+1)//2):
        if chi(u*u-4,p)!=-1:
            continue
        s,d,z = reciprocal_row(u,p)
        count_pairs += 1
        if fullhorner or count_pairs<=3:
            # y⁻¹=u−y; compare with the unfiltered polynomial at y².
            direct = coords(u,[c for a in coeffs for c in (a,0)],p)
            assert direct == ((s+u*d)%p,(-d)%p)
        shift_unit = shift_unit*((s-1)**2+u*(s-1)*d+d*d)%p
        if z:
            unit=unit*z%p
        else:
            assert (s,d)==(0,0)
            t = (u*u-2)%p
            assert (g % nmod_poly([1,-t%p,1],p)).is_zero()
            h,w,ab=deep(n,p,u)
            hits.append((u,h,w,ab))
    assert 2*count_pairs==n-1 and unit==independent_unit
    assert len(hits)*2==g.degree()
    for _,_,w,_ in hits:
        unit=unit*w%p
    v=2*sum(h for _,h,_,_ in hits)
    disc_unit = ((-1)**((n-1)//2)*n*unit)%p
    h = nmod_poly([0]+coeffs[1:],p)
    assert shift_unit == int(critical.resultant(h))
    identity = sum(coeffs[1:]) % p
    assert identity == (2-2*qferm(2,p)) % p
    return v,unit,disc_unit,chi(disc_unit,p),hits,count_pairs,(identity,shift_unit)


def all_stride_controls():
    count_rows=0
    for p in primerange(7,110):
        for n in range(3,p,2):
            if (p+1)%n:
                continue
            k=(p+1)//n
            poly = coefficients(n,p)
            for u in range(p):
                if chi(u*u-4,p)!=-1:
                    continue
                U = lucas(u,p,p*p)
                q=qferm(2-U,p)
                # Check the scalar identity against the entire finite log,
                # not the already-filtered coefficient list.
                ell = coords(u,[0]+[pow(i,-1,p) for i in range(1,p)],p)
                H=q*pow(2,-1,p)%p
                assert ell == ((u-1)*H%p,-H%p)
                # Independently filter the p−1 series by exact k-strides,
                # rebuild the endpoint term, and compare to the actual F_n.
                cs=[0]*k*(n+1)
                cs[0]=(1+pow(n,-1,p))%p
                for j in range(1,n):
                    cs[k*j]=k*pow(k*j,-1,p)%p
                direct=[c if j%k==0 else 0 for c in poly for j in range(k)]
                assert coords(u,cs,p)==coords(u,direct,p)
                count_rows+=1
    return count_rows


def main():
    arg=ArgumentParser()
    arg.add_argument("--root-limit",type=int,default=271)
    arg.add_argument("--gcd-prime-limit",type=int,default=15000)
    args=arg.parse_args()
    vals=[]
    for s in range(3,args.root_limit+1,2):
        n=s*s
        M=1<<(n.bit_length()-1)
        if 6*M<=4*n<7*M and isprime(2*n-1):
            row=edge(n,2*n-1,fullhorner=s<25)
            vals.append((s,n,2*n-1,row))
            print(vals[-1],flush=True)
    known={
        7:(0,42,21,-1), 21:(0,479,680,-1),
        59:(0,4698,2349,1), 113:(0,1339,13438,1)}
    for s,n,p,row in vals:
        if s in known:
            # The primary norm and character, independently verified.
            want=known[s]
            assert row[:4]==want
    roots = {59,81,157,231,237}
    found = set()
    for s,n,p,row in vals:
        at_identity,shift = row[-1]
        if at_identity and chi(shift,p)==-1:
            found.add(s)
            for a in count(1):
                N = n*p**(2*a)
                M = 1<<(N.bit_length()-1)
                if 6*M<=4*N<7*M:
                    print("ramified strict-Q3 family",s,p,shift,a,N)
                    break
    assert found & roots == {r for r in roots if r <= args.root_limit}
    # Separate known-degree witness: largest 19-power 19², leading digit 9.
    p,n = 19,3481
    band = nmod_poly([0]+[pow(i,-1,p) for i in range(1,10)],p)
    assert int(nmod_poly([1]*n,p).resultant(band))==3 and chi(3,p)==-1
    checked=0
    for p in primerange(5,args.gcd_prime_limit+1):
        if p%4!=1:
            continue
        n=(p+1)//2
        f=nmod_poly(coefficients(n,p),p)
        g=nmod_poly([1]*n,p).gcd(f)
        checked+=1
        if g.degree()>0:
            print("positive gcd control",n,p,g,edge(n,p,True),flush=True)
    print("PASS:",len(vals),"Q3 degrees,",sum(row[-1][5] for row in vals),
          "norm-one pairs,",checked,"edge gcds,",all_stride_controls(),"stride/ell rows")


if __name__=="__main__":
    main()
