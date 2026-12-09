#!/usr/bin/env python3
"""Exact unbalanced CM phase, coefficient box, ideal, and exclusion checks."""
from fractions import Fraction
from math import gcd, isqrt, lcm, prod

from sympy import Matrix, Poly, Symbol, cyclotomic_poly, divisors, factorint, n_order, primerange, totient
from sympy.matrices.normalforms import hermite_normal_form
from sympy.ntheory.modular import crt

X=Symbol("x")


def vp(x,p):
    assert x
    a=0
    while x%p==0:
        x//=p
        a+=1
    return a


def phase_weight(D,k,p):
    t=4*p%D
    return max(0,k-min(t,D-t))


def power_basis(D):
    ph=Poly(cyclotomic_poly(D,X),X)
    dim=ph.degree()
    powers=[]
    b=Poly(1,X)
    for _ in range(D):
        powers.append([int(b.nth(i)) for i in range(dim)])
        b=(b*Poly(X,X)).rem(ph)
    assert b==Poly(1,X)
    return ph,powers


def rank_mod(rows,p,d):
    M=[[v%p for v in row] for row in rows]
    k=0
    for j in range(d):
        pivot=next((i for i in range(k,len(M)) if M[i][j]),None)
        if pivot is None:
            continue
        M[pivot],M[k]=M[k],M[pivot]
        inv=pow(M[k][j],-1,p)
        M[k]=[v*inv%p for v in M[k]]
        for i in range(k+1,len(M)):
            u=M[i][j]
            if u:
                M[i]=[(a-u*b)%p for a,b in zip(M[i],M[k])]
        k+=1
    return k


def block_rows(D,k,p,powers):
    t=4*p%D
    cols=[powers[(t+i)%D] for i in range(k)]+powers[:k]
    return list(zip(*cols))


def phase_grid():
    count=independent=collisions=0
    for D in (9,25,27,49,81,125,169,243,343):
        ph,powers=power_basis(D)
        n=3*D if D%3 else 5*D
        nu=ph.degree()
        for k in {2,max(2,nu//4),max(2,nu//2-1)}:
            for p in primerange(n//2+1,n+1):
                if n%p==0:
                    continue
                t=4*p%D
                M=block_rows(D,k,p,powers)
                a=set(range(k));b={(t+i)%D for i in a}
                w=phase_weight(D,k,p)
                assert len(a&b)==w
                rank=rank_mod(M,p,2*k)
                assert rank<=2*k-w
                collisions+=w>0
                if k<=t<=nu-k:
                    assert rank==2*k
                    independent+=1
                count+=1
    return count,independent,collisions


def reduced_phi(n,coeffs):
    P=Poly(cyclotomic_poly(n,X),X)
    A=Poly.from_list(coeffs[::-1],X).rem(P)
    return P,A


def lcm_harmonic(n,d):
    L=lcm(*range(1,n+1))
    a=[0]*d
    a[0]=L
    for i in range(1,n+1):
        a[i%d]+=L//i
    return a,L


def multmat(A,P):
    m=P.degree()
    cols=[]
    for _ in range(m):
        cols.append([int(A.nth(i)) for i in range(m)])
        A=A.mul(Poly(X,X)).rem(P)
    return Matrix(cols).T


def compose_pow(A,j,P,d):
    out=[0]*d
    for i in range(P.degree()):
        out[i*j%d]+=int(A.nth(i))
    return Poly.from_list(out[::-1],X).rem(P)


def norm(A,P):
    return abs(int(P.resultant(A)))


def hnf_norm(H):
    return prod(abs(int(H[i,i])) for i in range(H.rows))


def coeff_lattice(D,k,Psel,powers):
    basis=[list(map(int,row)) for row in Matrix.eye(2*k).tolist()]
    for p in Psel:
        for row in block_rows(D,k,p,powers):
            a=[sum(v*w for v,w in zip(row,b))%p for b in basis]
            pivot=next((i for i,v in enumerate(a) if v),None)
            if pivot is None:
                continue
            inv=pow(a[pivot],-1,p)
            z=basis[pivot]
            basis=[[p*v for v in z] if i==pivot else
                   [x-(a[i]*inv%p)*y for x,y in zip(b,z)]
                   for i,b in enumerate(basis)]
        basis=[list(map(int,row)) for row in Matrix(basis).lll().tolist()]
    z=basis[0]
    assert any(z)
    for p in Psel:
        assert all(sum(v*w for v,w in zip(row,z))%p==0
                   for row in block_rows(D,k,p,powers))
    return z


def actual_box(n,d,D,k):
    E=d//D
    j=int(crt([D,E],[1,-1])[0])
    eta=int(crt([D,E],[1,0])[0])
    a,L=lcm_harmonic(n,d)
    P,A=reduced_phi(d,a)
    B=A.mul(compose_pow(A,j,P,d)).rem(P)
    C=compose_pow(B,d-1,P,d)
    R=norm(A,P)
    assert norm(B,P)==R*R and norm(C,P)==R*R
    J=hermite_normal_form(multmat(B,P).row_join(multmat(C,P)),D=R*R)
    Jn=hnf_norm(J)
    assert (R*R)%Jn==0
    den=isqrt(R*R//Jn)
    assert den**2*Jn==R*R
    degree=P.degree()//2
    psel=[]
    injection=[]
    for p in primerange(n//2+1,n+1):
        assert n%p and R%p
        # Explicit actual numerator B in the K power basis versus its CRT phase.
        expect=Poly(pow(L//p,2,p)*X**(eta*(2*p)%d),X).rem(P)
        assert all(int((B-expect).nth(i))%p==0 for i in range(P.degree()))
        if phase_weight(D,k,p):
            psel.append(p)
        if k<=4*p%D<=int(totient(D))-k:
            injection.append(p)
    assert psel and injection
    W=prod(p**phase_weight(D,k,p) for p in psel)
    assert den**(2*k)*(2*k)**(2*k*degree)>=W**degree
    _,powers=power_basis(D)
    c=coeff_lattice(D,k,psel,powers)
    U=Poly(sum(c[i]*X**(eta*i%d) for i in range(k)),X)
    V=Poly(sum(c[k+i]*X**(eta*i%d) for i in range(k)),X)
    delta=(U*B+V*C).rem(P)
    m=prod(psel)
    assert not delta.is_zero
    coeff=[int(delta.nth(i)) for i in range(P.degree())]
    assert all(a%m==0 for a in coeff)
    column=Matrix([a//m for a in coeff])
    assert all(q.q==1 for q in J.inv()*column)
    assert den*sum(map(abs,c))**degree>=m**degree
    return n,d,D,k,len(psel),len(injection),den.bit_length(),W.bit_length()


def exact_hard_inert_control():
    # Q3 n=3^10 * 7^6, larger component 7^6.  d=21, target retains
    # the 7 component (H flips only the 3 component). p=13 flips 7.
    n,s,d,p,e,cap=6947055801,83349,21,13,8,4
    assert n==s*s==3**10*7**6 and 7**6>3**10
    t=1<<(n.bit_length()-1)
    assert 6*t<=4*n<7*t and 8*p**e<=n<9*p**e
    assert n_order(p,3)==1 and n_order(p,7)==2
    # In normalized p^e F_n only multiples of p^(e-cap+1) can survive.
    mod=p**cap
    a=[0]*d
    a[0]=p**e%mod
    stride=p**(e-cap+1)
    for k in range(stride,n+1,stride):
        j=vp(k,p)
        a[k%d]=(a[k%d]+p**(e-j)*pow(k//p**j,-1,mod))%mod
    P,A=reduced_phi(d,a)
    R=norm(A,P)
    assert vp(R,p)==2
    g=Poly(P,X,modulus=p).gcd(Poly(A,X,modulus=p))
    assert g.degree()==2 and g.is_irreducible
    j=int(crt([7,3],[1,-1])[0])
    B=A.mul(compose_pow(A,j,P,d)).rem(P)
    C=compose_pow(B,d-1,P,d)
    O=mod*Matrix.eye(P.degree())
    b_idx=hnf_norm(hermite_normal_form(multmat(B,P).row_join(O)))
    bc_idx=hnf_norm(hermite_normal_form(multmat(B,P).row_join(multmat(C,P)).row_join(O)))
    assert vp(b_idx,p)==vp(bc_idx,p)==4
    return n,d,p,e,g.as_expr(),2,0


def exact_periodic_windows():
    """Validate the interval pullback used in the analytic phase argument."""
    count=0
    for D,m in ((7**4,5**4),(11**4,3**2)):
        n=D*m
        primes=list(primerange(n//2+1,n+1))
        k=int(totient(D))//3
        # Derive the same tent sum independently on ascending/descending
        # phase subintervals using exact integer bounds and affine weights.
        tot=0
        found=[]
        for j in range(2*n//D,4*n//D+1):
            for l,h,sign,b in ((0,k, -1,k),(D-k,D,1,k-D)):
                lo=max(n//2+1,(j*D+l+3)//4)
                hi=min(n+1,(j*D+h+3)//4)
                for p in primerange(lo,hi):
                    tot+=b+sign*(4*p-j*D)
            lo=max(n//2+1,(j*D+k+3)//4)
            hi=min(n+1,(j*D+int(totient(D))-k+4)//4)
            found.extend(primerange(lo,hi))
        assert tot==sum(phase_weight(D,k,p) for p in primes)
        assert found==[p for p in primes if k<=4*p%D<=int(totient(D))-k]
        assert tot and found
        count+=len(primes)
    return count



def crt_two_part_filter():
    rows=classes=refined=0
    for n in (17**2,17**4,3**10,441,97**2*3**2,3**2*5**2*17**2,3**4*11**2*13**2):
        es=factorint(n)
        q=max(es,key=lambda r:r**es[r])
        others=[r for r in es if r!=q]
        nu={r:vp(r-1,2) for r in es}
        v=nu[q]
        S=sum(nu.values())
        if not others:
            m2=0
            rho=Fraction(1,2**v)
        elif len(others)==1:
            w=nu[others[0]]
            m2=w-1
            rho=Fraction(1+sum(2**(j-1+min(v,j-1)) for j in range(1,w+1)),2**S)
        else:
            m2=max(nu[r] for r in others)
            gone_c=sum(2**((j-1)*len(es)) for j in range(1,min(nu.values())+1))
            gone_q=sum(2**(j-1+sum(min(nu[r],j-1) for r in others))
                       for j in range(1,v+1))
            rho=1-Fraction(gone_c+gone_q,2**S)
        F=2**max(0,v-m2)
        assert 0<rho<=Fraction(1,F)
        la=lcm(*(r-1 for r in es))
        Q=prod(r**max(0,a-1-vp(la,r)) for r,a in es.items())
        assert Q>=max(r**(a-1) for r,a in es.items())
        assert Q**(2*len(es))>=n
        order={r:[None]+[vp(int(n_order(p,r)),2) for p in range(1,r)] for r in es}
        rad=prod(es)
        for M in sorted({lcm(int(m),rad) for m in divisors(n)}):
            total=retained=coarse=0
            for p in range(1,M):
                if pow(p,la,M)!=1:
                    continue
                total+=1
                coarse+=pow(p,(q-1)//F,q)==1
                a=[order[r][p%r] for r in es]
                top=max(a)
                max_primes={r for r,j in zip(es,a) if j==top}
                retained+=top==0 or (len(max_primes)!=len(es) and max_primes!={q})
            assert total==F*coarse and total*rho==retained
            rows+=1
            classes+=total
            refined+=retained
    return rows,classes,refined


if __name__=="__main__":
    print("exact phase rows, injective rows, positive overlap:",phase_grid(),flush=True)
    for n,d,D,k in ((225,15,5,2),(441,21,7,2),(99,33,11,4)):
        print("actual coefficient box and ideal",actual_box(n,d,D,k),flush=True)
    print("actual Q3 inert deletion:",exact_hard_inert_control(),flush=True)
    print("independent periodic pullback prime rows:",exact_periodic_windows(),flush=True)
    print("CRT quotient count before/after 2-part filter:",crt_two_part_filter(),flush=True)
