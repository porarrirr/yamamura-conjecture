"""Exact finite arithmetic for the singular 59-adic last band (not a Lean proof)."""
from math import gcd, isqrt, prod
from sympy import Poly, symbols

P=59; P2=P*P; L=P**8-1; x=symbols('x')
ROOTS=(4,5,12,15,16,21,45,48)
BASE=(33,38,56,40,32,23,6,47)
GOOD=(6,7,8,10,13,15,19,20,25,28,30,32,33,38,40,41,42,45,46,49,51,53,55)
ZERO=(4,9,21,35,43)

def poly(a): return Poly(a,x,modulus=P)
H=poly(sum(pow(j,-1,P)*x**j for j in range(1,P)))
D=poly(prod(x-a for a in ROOTS))

def chi(a):
    a=pow(a%P,(P-1)//2,P)
    return -1 if a==P-1 else a

def values(r):
    return tuple((b+sum(pow(a,j,P)*pow(j,-1,P) for j in range(1,r+1)))%P
                 for a,b in zip(ROOTS,BASE))

def geom(n,f):
    a,b=poly(1),poly(0)
    for bit in bin(n)[2:]:
        b=(b*(poly(1)+a)).rem(f)
        a=(a*a).rem(f)
        if bit=='1':
            b=(b+a).rem(f)
            a=(a*poly(x)).rem(f)
    return b

def complement(n):
    # E=G_n/D. Compute E mod H without inverting D at its roots.
    g=geom(n,D*H)
    E=g.exquo(D)
    assert E.degree()<H.degree()
    # Res(E_full,H) = lc(H)^(deg E_full-deg E) Res(H,E)
    return pow(int(H.LC())%P,n-1-D.degree()-E.degree(),P)*int(H.resultant(E))%P

def direct_values(n,e):
    # Direct surviving coefficients of q F_n modulo p^2, without block cancellation.
    q=P**e; stride=q//P
    result=[]
    for a in ROOTS:
        z=pow(a,P,P2)
        assert pow(z,n,P2)==1 and pow(z,P,P2)==z
        A=q%P2
        for j in range(1,n//stride+1):
            coeff=pow(j//P,-1,P2) if j%P==0 else P*pow(j,-1,P2)
            A=(A+coeff*pow(z,j*stride,P2))%P2
        assert A%P==0
        result.append(A//P)
    return tuple(result)

def example(e,r):
    q=P**(e-1)
    lo=isqrt((58*P+r)*q-1)+1; hi=isqrt((58*P+r+1)*q-1)
    s=29+58*((lo-29+57)//58)
    while s<=hi:
        if s%P and gcd(s,L)==29: return s
        s+=58
    raise AssertionError((e,r))

if __name__=='__main__':
    fs=H.factor_list()[1]
    assert sorted((f.degree(),e) for f,e in fs)==[(1,1)]*2+[(1,2)]*12+[(2,1)]*4+[(8,1)]*3
    assert L%841!=0 and L%29==0
    assert H.gcd(poly(x**29-1))==D*poly(x-1)
    assert int(D.eval(1))%P==49
    assert all(pow(a,29,P)==1 and a!=1 for a in ROOTS)
    assert {pow(a,-1,P) for a in ROOTS}==set(ROOTS)
    b=tuple(sum(pow(pow(a,P,P2),j,P2)*pow(j,-1,P2) for j in range(1,P))%P2//P for a in ROOTS)
    assert b==BASE
    assert tuple(r for r in range(P) if chi(prod(values(r)))==-1)==GOOD
    assert tuple(r for r in range(P) if chi(prod(values(r)))==0)==ZERO
    for r in range(P):
        s=example(7,r); n=s*s
        assert direct_values(n,7)==values(r)
        if r in (0,4,6,7,21,58):
            assert H.gcd(geom(n,H))==D
            assert chi(complement(n))==1
    for e in (9,10):
        s=example(e,6); n=s*s; Q=1<<(n.bit_length()-1)
        assert 3*Q<=2*n and 4*n<7*Q
        assert direct_values(n,e)==values(6) and chi(complement(n))==1
        print('dyadic-unresolved witness:',e,s,n,values(6),flush=True)
    print('59 digit cases, 472 direct root values, 6 gcd and complement checks; 2 additional dyadic examples')
