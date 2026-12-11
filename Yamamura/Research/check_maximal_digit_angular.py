"""Exact angular resultant checks and quadratic depth-one witness replay."""
from math import isqrt, lcm
from flint import nmod_poly, fmpz_poly
from sympy import primerange


def harmonic(p):
    return nmod_poly([0]+[pow(j,-1,p) for j in range(1,p)],p)


def singular(p,n,H):
    X=nmod_poly([0,1],p)
    Z=H.gcd(X.pow_mod(n,H)-1)
    return Z // Z.gcd(X-1)


def char(a,p):
    u=pow(int(a)%p,(p-1)//2,p)
    return -1 if u==p-1 else u


def angular_step(p,e,n,c,perturb=False):
    """Lift x into a quadratic etale algebra and evaluate p^e F_n mod p^2."""
    P=p*p
    C=c+(p if perturb else 0)
    D=1+(2*p if perturb else 0)
    def mul(a,b):
        u,v=a
        x,y=b
        z=v*y
        return (u*x-D*z)%P,(u*y+v*x-C*z)%P
    def power(a,k):
        r=(1,0)
        while k:
            if k%2:
                r=mul(r,a)
            a=mul(a,a)
            k//=2
        return r
    z=power((0,1),n)
    err=((z[0]-1)%P,z[1])
    corr=mul(err,(0,1))
    inv=pow(n,-1,p)
    z=(-corr[0]*inv%P,(1-corr[1]*inv)%P)
    assert power(z,n)==(1,0)
    a=power(z,p**(e-1))
    w=a
    u,v=p*int(e==1),0
    for k in range(1,n//p**(e-1)+1):
        coeff=pow(k//p,-1,P) if k%p==0 else p*pow(k,-1,p)
        u,v=(u+w[0]*coeff)%P,(v+w[1]*coeff)%P
        w=mul(w,a)
    assert u%p==v%p==0
    u,v=u//p,v//p
    return u,v,(u*u-c*u*v+v*v)%p


def independent_11_cyclotomic(n,e):
    """Direct original denominator scan in Z/121[z]/Phi_3(z)."""
    p=11
    counts=[0,0,0]
    for j in range(1,n+1):
        d=j
        w=0
        while d%p==0:
            w+=1
            d//=p
        if w>=e-1:
            counts[j%3]+=p**(e-w)*pow(d,-1,121)
    return ((counts[0]-counts[2])%121)//11,((counts[1]-counts[2])%121)//11


def strict_q3(n):
    K=n.bit_length()-1
    return 3*2**K<=2*n and 4*n<7*2**K


def main():
    checks=singular_checks=regular_nonsquares=0
    for p in primerange(3,160):
        H=harmonic(p)
        for n in range(1,402,2):
            if n%p==0:
                continue
            S=nmod_poly([1]*n,p)
            Z=S.gcd(H)
            assert Z==singular(p,n,H)
            C=(int(Z(1))*int(Z(-1)))%p
            raw=int((S//Z).resultant(H))
            assert C and raw and char(raw,p)==char(n*pow(C,-1,p),p)
            checks+=1
            singular_checks+=bool(Z.degree())
            regular_nonsquares+=bool(Z.degree()) and char(raw,p)==-1

    # Original exact rational critical product at several small actual degrees.
    for n,p,e in [(7,3,1),(25,3,2),(123,5,2),(115,11,1)]:
        assert n%p and n//p**e==p-1
        D=lcm(*range(1,n+1))
        F=fmpz_poly([D]+[D//j for j in range(1,n+1)])
        numerator=int(fmpz_poly([1]*n).resultant(F))
        den=D**(n-1)
        def peel(k):
            v=0
            while k%p==0:
                v+=1
                k//=p
            return v,k%p
        v,U=peel(numerator)
        w,V=peel(den)
        assert v-w==-e*(n-1)
        assert char((-1)**((n-1)//2)*n*U*pow(V,-1,p),p)==char((-1)**((n-1)//2),p)

    for n,p,e,c,witness in [(13689,11,3,1,True),(832957321,61,4,16,False),
                             (824651058609,97,5,18,True),(1661894831025,109,5,84,False),
                             (6597320675625,137,5,4,True),(12595401,233,2,109,False)]:
        assert isqrt(n)**2==n and n%p and strict_q3(n) and n//p**e==p-1
        Z=singular(p,n,harmonic(p))
        assert Z==nmod_poly([1,c,1],p)
        u,v,N=angular_step(p,e,n,c)
        assert N and angular_step(p,e,n,c,True)==(u,v,N)
        correction=(4-c*c)%p
        assert (char(N*pow(correction,-1,p),p)==-1)==witness
        if p==11:
            assert independent_11_cyclotomic(n,e)==(u,v)
        print("Q3",n,p,e,c,u,v,N,correction,witness)

    H=harmonic(11)
    P=1320
    degrees=[M.degree() for M,_ in H.factor()[1] if M(0)!=0]
    assert lcm(2*11,*(11**f-1 for f in degrees))==P
    good=0
    for e in range(2,201):
        low,high=113*11**(e-1),114*11**(e-1)
        K=low.bit_length()-1
        if 3*2**K>2*low or 4*high>7*2**K:
            continue
        s=isqrt(low-1)+1
        s+=(117-s)%P
        n=s*s
        if n>=high:
            continue
        assert strict_q3(n) and n//11**(e-1)==113
        assert singular(11,n,H)==nmod_poly([1,1,1],11)
        assert angular_step(11,e,n,1)[2]==2
        good+=1
    print("resultants/singular/nonsquare regular parts/explicit tower epochs",checks,singular_checks,regular_nonsquares,good)


if __name__=="__main__":
    main()
