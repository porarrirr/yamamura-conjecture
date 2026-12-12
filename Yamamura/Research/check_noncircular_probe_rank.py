"""Exact noncircular S-unit reciprocity source at the prescribed 113²."""
from math import gcd, isqrt, prod
from flint import fmpz_mod_poly_ctx, nmod_poly
from sympy import primerange

Q=113
N=Q**2
M=(Q-1)//2
P=412670427844921037470771
R5=157626077284798815290324
X=nmod_poly([0,1],2)
D=X**8+1
CYC=X**M+1
PRIMARY=((X**7+1)//(X+1))**8


def mask(w):
    return sum(int(w[i])<<i for i in range(M))


def chi(value,p):
    leg=pow(value%p,(p-1)//2,p)
    assert leg in (1,p-1)
    return int(leg==p-1)


def filt(bits):
    return (D*nmod_poly(bits,2))%CYC


def prime_small(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def certificates():
    assert prime_small(Q)
    factors={2:1,3:1,5:1,7:2,13:1,29:1,37:1,113:1,
             281:1,797:1,14503:1,54833:1}
    assert all(prime_small(p) for p in factors) and prod(p**e for p,e in factors.items())==P-1
    witness=next(a for a in range(2,101) if pow(a,P-1,P)==1 and all(
        gcd(pow(a,(P-1)//p,P)-1,P)==1 for p in factors))
    a,b=2,3
    for _ in range(Q-1):
        a,b=b,3*b-a
    assert b-2==P*P
    assert P%Q==1 and P%N==4182 and P>N
    assert pow(R5,2,P)==5
    y=(3+R5)*pow(2,-1,P)%P
    assert y!=1 and pow(y,Q,P)==1 and (y+pow(y,-1,P))%P==3
    print("auxiliary norm prime, Lucas certificate base",witness,"root",y,flush=True)
    return y


def anchors():
    assert pow(3,M,Q)==Q-1 and pow(3,16,Q)!=1
    low=[]
    for p in primerange(3,N+1):
        if p%Q!=1:
            continue
        x=nmod_poly([0,1],p)
        k=p
        while k*p<=N:
            k*=p
        b=N//k
        h=nmod_poly([0]+[pow(j,-1,p) for j in range(1,b+1)],p)
        r=h.gcd(x.pow_mod(N,h)-1)
        if r(1)==0:
            r//=x-1
        if r.degree():
            low.append((p,r.degree(),int(r[0])))
    assert low==[(227,1,91)]
    w1=nmod_poly([],2)
    w2=nmod_poly([],2)
    for p,r,digit in [(227,136,105),(8878411,7201161,3178407)]:
        assert prime_small(p) and p%Q==1 and pow(r,Q,p)==1 and r!=1
        assert p%N!=1
        if p>N:
            x=nmod_poly([0,1],p)
            F=nmod_poly([1]+[pow(j,-1,p) for j in range(1,N+1)],p)
            assert F.gcd((x**N-1)//(x-1))==x-r
        else:
            assert p*p>N and N//p<Q
        p2=p*p
        rr=pow(r,p,p2)
        assert pow(rr,Q,p2)==1
        z,value=1,(p if p<=N else 1)
        for j in range(1,N+1):
            z=z*rr%p2
            if p>N:
                coeff=pow(j,-1,p2)
            else:
                coeff=p*pow(j,-1,p2) if j%p else pow(j//p,-1,p2)
            value+=z*coeff
        assert value%p2==p*digit,(p,value%p2,value%p2//p)
        ys=[pow(r,pow(3,j,Q),p) for j in range(M)]
        w1+=filt([chi(1+y,p) for y in ys])
        w2+=filt([chi(3-y-pow(y,-1,p),p) for y in ys])
    assert mask(w1)==0xca8581987ca18b and mask(w2)==0x274d3ccddf7236
    return w1,w2


def auxiliary(y):
    C=fmpz_mod_poly_ctx(P)
    z=C([0,1])
    H=[C([1]+[pow(Q*j,-1,P) for j in range(1,Q+1)])]
    H += [C([pow(i+Q*j,-1,P) for j in range(Q)]) for i in range(1,Q)]
    F=C([1]+[pow(j,-1,P) for j in range(1,N+1)])
    lower=C([int(row(1)) for row in H])
    values=[]
    for i in range(Q-1):
        r=pow(y,pow(3,i,Q),P)
        g=z**Q-r
        folded=C([int(row(r)) for row in H])
        l,u=int(lower(r)),int(g.resultant(folded))
        assert l and u  # neither packet has any positive depth above P
        if i in (0,1,Q-2):
            assert int(F(r))==l and int(g.resultant(F%g))==u
        values.append((l,u))
    # The auxiliary unit has one place of depth one at index 0.
    # In the k-shifted Hilbert word its angular source is at index -k.
    w=[]
    for j in range(2):
        chars=[chi(values[(-i)%M][j]*values[(-i)%M+M][j],P)
               for i in range(M)]
        w.append(filt(chars))
    assert [mask(u) for u in w]==[0x95534b8d8ce569,0x2b05b3d33d0f7c]
    return w


if __name__=="__main__":
    y=certificates()
    a,b=anchors()
    c,e=auxiliary(y)
    matrix=[a,(b+c)%CYC,nmod_poly([],2),e]
    assert [mask(t) for t in matrix]==[
        0xca8581987ca18b,0xb21e774053975f,0,0x2b05b3d33d0f7c]
    det=(a*e)%CYC
    assert det.gcd(PRIMARY)==1
    print("actual two-probe matrix",list(map(hex,map(mask,matrix))),
          "unit determinant modulo Phi_7^8",flush=True)
