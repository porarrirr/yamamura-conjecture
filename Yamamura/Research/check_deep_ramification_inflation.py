"""Independent original-term, derivative, and exact mixed norm checks."""
from math import comb, lcm
from flint import nmod_poly, fmpz_poly
from sympy import primerange


def vp(v,p):
    assert v
    e=0
    while v%p==0:
        e+=1
        v//=p
    return e


def harmonic(p,j):
    return nmod_poly([0]+[pow(i,-j,p) for i in range(1,p)],p)


def jet_type(p,M):
    X=nmod_poly([0,1],p)
    H=harmonic(p,1)
    D=harmonic(p,2)
    a=1 if not (H%M).is_zero() else 3 if M.degree()==1 else 2
    assert not (X%M).is_zero() and not ((X-1)%M).is_zero()
    for j in range(1,a+1):
        D=D.derivative()
        assert (D%M).is_zero()==(j<a)
    return a


def direct_difference(p,m,k,l,d,split=None):
    s=k-l+1
    precision=2*s+1
    P=p**precision
    degree=(p-1)*p**(l-1)
    # Eisenstein form of Phi_{p^l}(1+Pi).
    E=nmod_poly([sum(comb(j*p**(l-1),i) for j in range(p))%P
                 for i in range(degree+1)],P)
    if split is None:
        A=nmod_poly(list(map(int,fmpz_poly.cyclotomic(d).coeffs())),P)
    else:
        a=pow(split,p**(precision-1),P)
        assert pow(a,d,P)==1
        A=nmod_poly([-a,1],P)
    X=nmod_poly([0,1],P)
    tau,X1=X%A,X+1
    ap=[tau.pow_mod(i,A) for i in range(d)]
    bp=[X1.pow_mod(i,E)-1 for i in range(p**l)]
    out=[[0]*degree for _ in range(A.degree())]
    for j in range(1,m*p**k+1):
        if j%p**l==0:
            continue
        a=vp(j,p)
        c=p**(k-a)*pow(j//p**a,-1,P)%P
        U,V=ap[j%d],bp[j%p**l]
        for u,x in enumerate(U.coeffs()):
            for v,y in enumerate(V.coeffs()):
                out[u][v]=(out[u][v]+c*int(x)*int(y))%P
    j=jet_type(p,nmod_poly([int(c)%p for c in A.coeffs()],p))
    seen=min(vp(v,p)*degree+i for row in out for i,v in enumerate(row) if v)
    assert seen==2*s*degree+j*p**(l-1)
    return j


def centered_deep_475():
    p,m,k,d,prec=11,475,4,5,6
    n=m*p**k
    # p^2 times the predicted center, at precision p^6.
    P=p**prec
    a=pow(3,p**(prec-1),P)
    y=pow(a,p,P)
    assert pow(a,d,P)==1
    Y=[pow(y,i,P) for i in range(d)]
    A=[pow(a,i,P) for i in range(d)]
    def term(j,table):
        b=vp(j,p)
        return p**(2-b)*table[j%d]*pow(j//p**b,-1,P)
    S=sum(term(j,Y) for j in range(1,m+1))%P
    inv=pow(y-1,-1,P)
    H2=sum(A[i%d]*pow(i,-2,P) for i in range(1,p))%P
    H3=sum(A[i%d]*pow(i,-3,P) for i in range(1,p))%P
    predicted=(S-p**4*m*inv*H2+p**5*(m*m*inv-2*m*y*inv*inv)*H3)%P

    # Independent regrouping of original denominators, retaining only
    # indices divisible by p^(k-3) at this precision.
    alpha=pow(y,pow(pow(p,k,d),-1,d),P)
    Z=[pow(alpha,i,P) for i in range(d)]
    step=p**(k-3)
    original=0
    for j in range(1,n//step+1):
        b=vp(j,p)
        original=(original+p**(5-b)*Z[(step*j)%d]*pow(j//p**b,-1,P))%P
    assert original==predicted and vp(original,p)==5
    assert jet_type(p,nmod_poly([-3,1],p))==1
    return original//p**5


def norm_controls():
    rows=0
    for p,m,k,d in [(5,3,1,3),(5,3,2,3),(7,3,1,3),(7,3,2,3),
                    (7,5,1,5),(11,3,1,3),(11,3,2,3),(5,7,2,7)]:
        n=m*p**k
        D=lcm(*range(1,n+1))
        N=fmpz_poly([D]+[D//j for j in range(1,n+1)])
        for l in range(1,k+1):
            M=fmpz_poly.cyclotomic(d*p**l)
            R=int(M.resultant(N))
            a,b=vp(R,p),vp(D,p)
            val=a-b*M.degree()
            unit=R//p**a*pow(D//p**b,-M.degree(),p)%p
            assert val%2==0 and pow(unit,(p-1)//2,p)==1
            rows+=1
    return rows


def main():
    direct=[]
    for p,m,k,l,d,a in [(5,3,1,1,3,None),(5,3,2,1,3,None),(5,3,3,2,3,None),
                        (11,3,1,1,3,None),(11,3,2,1,3,None),(11,3,2,2,3,None),
                        (59,29,1,1,29,48),(11,475,1,1,5,3)]:
        direct.append(direct_difference(p,m,k,l,d,a))
    assert direct==[1,1,1,2,2,2,3,1]
    assert jet_type(227,nmod_poly([118,210,21,1],227))==2
    M=nmod_poly([118,210,21,1],227)
    a=nmod_poly([0,1],227)
    assert M.factor()[1]==[(M,1)] and a.pow_mod((227**3-1)//2,M)==1
    print("actual mixed depth-three center unit",centered_deep_475())
    checks=[0,0,0]
    for p in primerange(5,260):
        for M,_ in harmonic(p,1).factor()[1]:
            if M(0)==0 or M(1)==0 or M.degree()>6:
                continue
            order=p**M.degree()-1
            while order%2==0:
                order//=2
            if nmod_poly([0,1],p).pow_mod(order,M)==1:
                checks[jet_type(p,M)-1]+=1
    print("direct Eisenstein jet types / finite odd-torsion zero jets / exact mixed norm rows",
          direct,checks,norm_controls())


if __name__=="__main__":
    main()
