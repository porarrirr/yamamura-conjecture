"""Synchronized negative full angular units at certified prime-square degrees."""
from argparse import ArgumentParser
from itertools import islice
from math import gcd, isqrt, lcm
from flint import fmpz_mod_poly_ctx
from sympy import factorint, n_order, primerange


def nth(n,e):
    lo,hi=0,1<<((n.bit_length()+e-1)//e)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**e<=n:
            lo=m
        else:
            hi=m
    return lo


def ceil_sqrt(n):
    r=isqrt(n)
    return r+(r*r<n)


def band_probes(K,e, forbidden=1):
    N=1<<K
    lo,hi=nth(3*N//5,e),nth(7*N//10,e)
    return [p for p in primerange(lo,hi+1) if p%40==19 and 3*N<=5*p**e
            and 10*p**e<=7*N and (forbidden==1 or (p-1)%forbidden)]


def order(p):
    assert p%40==19
    d=int(n_order(p-2,p))
    assert d>1 and d%2 and ((p-1)//2)%d==0
    assert pow(-2,d,p)==1 and all(pow(-2,d//j,p)!=1 for j in factorint(d))
    return d


def formula(q,p,e):
    n=q*q
    assert n%p and 2*p**e<=n<3*p**e
    return n*pow(2,-(n-1),p)*(pow(-2,n,p)-1)*pow(-3,-1,p)%p


def direct(q,p,e):
    """Build the original depth-normalized coefficient list, not H₂."""
    n=q*q
    c=fmpz_mod_poly_ctx(p)
    pp=p**e
    coeff=[pp%p]
    for j in range(1,n+1):
        a,b=j,pp
        while a%p==0:
            a//=p
            b//=p
        coeff.append(b*pow(a,-1,p)%p)
    return int(c([1]*n).resultant(c(coeff)))*n%p


def dense_controls():
    total=hit=0
    for q in range(5,80,2):
        for p in list(primerange(19,q*q//2+1)):
            if p%40!=19 or q%p==0:
                continue
            e=1
            while p**(e+1)<=q*q:
                e+=1
            if not 2*p**e<=q*q<3*p**e:
                continue
            a=formula(q,p,e)
            assert a==direct(q,p,e)
            total+=1
            d=order(p)
            if q*q%d==4%d:
                assert pow(a,(p-1)//2,p)==p-1
                assert a==(q*pow(2,-(q*q-1)//2,p))**2*(-5)%p
                hit+=1
    print("dense actual resultants",total,"forced negatives",hit)


def pocklington_roots(K,orders,limit,residue=2):
    N=1<<K
    lo,hi=ceil_sqrt(3*N//2),ceil_sqrt(7*N//4)
    D=lcm(*orders)
    # CRT impose q=1 modulo F and q=residue modulo D. If F>sqrt(q),
    # a half-exponent residue -1 certifies primality by the order proof.
    F=1<<((hi.bit_length()+1)//2)
    assert F*F>hi and gcd(F,D)==1
    step=F*D
    a=1+F*((residue-1)*pow(F,-1,D)%D)
    first=a+step*(-((a-lo)//step))
    assert lo<=first<lo+step and first%D==residue%D
    allowed=(hi-first-1)//step+1
    for q in islice(range(first,hi,step),limit):
        if any(q%p==0 for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47)):
            continue
        for w in (3,5,7,11,13,17):
            if pow(w,(q-1)//2,q)==q-1:
                yield q,F,w,allowed,D
                break


def verify_panel(K,e,probes,limit):
    assert len(probes)==len(set(probes))
    N=1<<K
    for p in probes:
        assert p%40==19 and all(p%d for d in range(2,isqrt(p)+1))
        assert 3*N<=5*p**e and 10*p**e<=7*N
    ds=[order(p) for p in probes]
    anchors=[]
    for q,F,w,allowed,D in pocklington_roots(K,ds,limit):
        n=q*q
        assert 6*N<=4*n<7*N and q%D==2 and F*F>q and (q-1)%F==0
        assert pow(w,(q-1)//2,q)==q-1 and pow(w,q-1,q)==1
        rows=[]
        for p,d in zip(probes,ds):
            assert q*q%d==4%d and pow(-2,n,p)==16%p
            a=formula(q,p,e)
            unit_factor=(q*pow(2,-(n-1)//2,p))%p
            assert a==-5*unit_factor**2%p and pow(a,(p-1)//2,p)==p-1
            c=fmpz_mod_poly_ctx(p)
            x=c.gen()
            H=x+x*x*pow(2,-1,p)
            Srem=(x.pow_mod(n,H*(x-1))-1)//(x-1)
            alt=(n*pow(2,-(n-1),p)*int(H.monic().resultant(Srem)))%p
            assert a==alt
            rows.append((p,d,a))
        anchors.append((q,F,w,allowed,D,rows))
        if len(anchors)==3:
            break
    return anchors


def discover():
    for e in (48,56,64,72):
        for K in range(e*17,e*21,2):
            ps=band_probes(K,e)
            if len(ps)<12 or ps[-1]>1500000:
                continue
            for bad in (1,3,7):
                eligible=[p for p in ps if bad==1 or (p-1)%bad]
                if len(eligible)<12:
                    break
                probes=sorted(eligible,key=lambda p:(order(p),p))[:12]
                a=verify_panel(K,e,probes,400)
                if a:
                    print(K,e,probes,a,flush=True)
                if len(a)==3:
                    return


def check_fixed_panels():
    cases=[
        (920,48,[583859,583619,583339,583459,582299,582419,582499,582859,
                 582899,583019,583139,584099],400,3,1),
        (1062,52,[1395059,1392539,1392779,1393019,1393619,1393739,
                  1393979,1394579,1394699,1395179,1395419,1395659],250,1,3),
    ]
    for K,e,ps,limit,wanted,ell in cases:
        assert ell==1 or all((p-1)%ell for p in ps)
        results=verify_panel(K,e,ps,limit)
        assert len(results)>=wanted
        for q,F,w,allowed,D,rows in results:
            print("negative panel",K,e,"digits",len(str(q)),"prime square root",q)
            print("F, base, search slots, D",F,w,allowed,D,"rows",rows)
        if ell==1:
            q,F,w,allowed,D=next(pocklington_roots(K,[order(p) for p in ps],400,residue=1))
            assert q%D==1 and F*F>q and (q-1)%F==0 and pow(w,(q-1)//2,q)==q-1
            assert 6*(1<<K)<=4*q*q<7*(1<<K)
            assert all(pow(formula(q,p,e),(p-1)//2,p)==1 for p in ps)
            print("same 12 primes all positive",q,F,w)


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--discover",action="store_true")
    args=parser.parse_args()
    if args.discover:
        discover()
    else:
        dense_controls()
        check_fixed_panels()
