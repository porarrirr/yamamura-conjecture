"""Complete low-p Hilbert residual for fixed conductor 189 (python-flint 0.9)."""
from argparse import ArgumentParser
from math import isqrt
from flint import nmod_poly, fmpz_poly

J = (1, 2, 4, 8, 16, 31, 32, 47, 55, 59, 61, 62)
H = (1, 4, 16)
PHI = [0]*109
for k, v in enumerate([1,-1,0,1,-1,0,1,0,-1,1,0,-1,1]):
    PHI[9*k] = v


def primes_in_labels(bound, labels):
    mask = bytearray(b'\x01')*(bound+1)
    mask[:2] = b'\x00\x00'
    for p in range(2, isqrt(bound)+1):
        if mask[p]:
            mask[p*p:bound+1:p] = b'\x00'*((bound-p*p)//p+1)
    return (p for r in labels for p in range(r, bound+1, 63) if mask[p])


def label_and_beta(z, p):
    eta = sum(pow(z, 3*h, p) for h in J) % p
    prev = (14+eta-eta*eta)*pow(2, -1, p) % p
    beta = ((1+eta)*pow(1+prev,-1,p))%p
    return eta, beta, pow(beta,(p-1)//2,p)


def verify_periods():
    P = fmpz_poly.cyclotomic(63)
    def period(k):
        return sum((fmpz_poly([0]*(k*h%63)+[1]) for h in J), fmpz_poly()) % P
    x=period(1)
    assert (x**3-21*x-28)%P==0
    assert (x*x-3*x-14)%P==2*period(5)
    assert (14+x-x*x)%P==2*period(25)
    assert ((1+x)*(1+period(5))*(1+period(25)))%P==8


def fourth_control():
    n,p,x=466948881,71821,54997
    m,r=divmod(n,p)
    assert (m,r)==(6501,40560) and p*p>n
    X=nmod_poly([0,1],p)
    short=nmod_poly([pow(j,-1,p) for j in range(1,m+1)],p)
    g=(pow(X,n,short)-1).gcd(short)
    if g(1)==0:
        g//=X-1
    assert g==X-x
    p2=p*p
    w=pow(x,p,p2)
    assert pow(w,189,p2)==1
    v=pow(w,p,p2)
    full=prefix=0
    wj=1
    for j in range(1,p):
        wj=wj*w%p
        z=wj*pow(j,-1,p)
        full+=z
        if j<=r:
            prefix+=z
    g=lead=0
    vi=1
    for i in range(1,m+1):
        g+=vi
        vi=vi*v%p2
        lead+=vi*pow(i,-1,p2)
    assert (p+lead+p*(g*full+vi*prefix))%p2==p*39770


def check(n, want_count, want_hits):
    m2 = 1 << (n.bit_length()-1)
    assert n%189==0 and 6*m2 < 4*n < 7*m2
    count = 0
    hits = []
    assert fmpz_poly.cyclotomic(189) == fmpz_poly(PHI)
    for p in primes_in_labels(n//2, H):
        assert n%p
        pp = p
        while pp*p <= n:
            pp *= p
        m = n//pp
        if m<2:
            continue
        assert m<p
        coefficients = [0]*min(m,189)
        for j in range(1,m+1):
            coefficients[(j-1)%189] += pow(j,-1,p)
        common = nmod_poly(coefficients, p).gcd(nmod_poly(PHI, p))
        if common.degree()>0:
            for f, _ in common.factor()[1]:
                # Once there is a real station we require an exact
                # split residue test here; never classify larger factors silent.
                assert f.degree()==1, (n,p,m,f)
                z = -int(f[0])%p
                eta,beta,sign = label_and_beta(z,p)
                hits.append((p,m,z,eta,beta,sign))
        count += 1
    assert count==want_count and sorted(hits)==sorted(want_hits)
    print("complete low station scan", n, count, hits, flush=True)


if __name__=="__main__":
    cli=ArgumentParser()
    cli.add_argument("--wide",action="store_true")
    verify_periods()
    fourth_control()
    check(1750329,5765,[])
    check(26040609,70735,[])
    if cli.parse_args().wide:
        check(234365481,557219,[(18584749,12,3165781,12125491,7022951,1)])
        check(466948881,1068446,[(2269,90,713,1982,1662,1),
                               (71821,6501,54997,66276,8838,71820)])
