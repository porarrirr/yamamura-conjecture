"""Exact finite controls for prime-square growing escape; not a proof of prime distribution."""
from math import lcm
import sympy as s

X = s.Symbol('X')

def harmonic(p, m):
    return s.Poly(sum(pow(j,-1,p)*X**(j-1) for j in range(1,m+1)), X, modulus=p)

def modpow_x(e, f):
    a = s.Poly(X, X, modulus=f.get_modulus()).rem(f)
    b = s.Poly(1, X, modulus=f.get_modulus()).rem(f)
    while e:
        if e & 1: b = (a*b).rem(f)
        a = (a*a).rem(f); e //= 2
    return b

def period(p, m):
    return lcm(p, p-1, *(p**a-1 for a in range(1,m)))

# Phi_q-1=(X^q-X)/(X-1) is divisible by g_m whenever
# q=1 modulo period. Verify even at repeated roots by using (X-1)g_m.
controls=0
for p in list(s.primerange(3,18)):
    for m in range(1,p):
        M=period(p,m)
        f=harmonic(p,m)
        q=1+M*17  # q need not be prime for the geometric identity
        g=f*s.Poly(X-1,X,modulus=p)
        assert (modpow_x(q,g)-s.Poly(X,X,modulus=p)).rem(g).is_zero
        assert (q-1)%(p-1)==0
        for a in range(1,p):
            assert pow(a,q-1,p)==1 and pow(a,q*(q-1),p)==1
        controls+=1
print('polynomial period controls:',controls)

# Direct small-degree ACTUAL norm residues: reduce L F_n modulo p,
# then take the finite-field resultant, rather than just checking a character.
actual=0
for q in [5,7,13,19]:
    n=q*q
    L=lcm(*range(1,n+1))
    for p in list(s.primerange(3,min(q,14))):
        pe=1
        while pe*p<=n: pe*=p
        m=n//pe
        if (q-1)%period(p,m): continue
        f=s.Poly(L%p+sum((L//j%p)*X**j for j in range(1,n+1)),X,modulus=p)
        for d in [q,n]:
            phi=s.Poly(s.cyclotomic_poly(d,X),X,modulus=p)
            # f remainder valid since phi monic; compare directly.
            assert int(phi.resultant(f.rem(phi)))%p==1
            actual+=1
print('direct actual odd-prime norm controls:',actual)
assert actual>0

# Independent direct integer resultants of mod-8 representatives.
# For hard q>=5, A=L F_n has reduction u*P(X^(2^(k-2))).
# Raising roots to 2^(k-2) permutes every odd cyclotomic orbit.
P=4*X+2*X**2+4*X**3+X**4+4*X**5+6*X**6
c8=0
for q in [5,7,29,41]:
    n=q*q;k=n.bit_length()-1
    assert 6*2**k<=4*n<7*2**k
    for d in [q,n]:
        assert int(s.resultant(s.cyclotomic_poly(d,X),P,X))%8==1
        c8+=1
    if q<=7:
        L=lcm(*range(1,n+1));u=L//2**k;h=2**(k-2)
        a=s.Poly(L%8+sum((L//j%8)*X**j for j in range(1,n+1)),X)
        b=s.Poly(u*P.subs(X,X**h),X)
        assert all(int(v)%8==0 for v in (a-b).all_coeffs())
        for d in [q,n]:
            assert int(s.resultant(s.cyclotomic_poly(d,X),a.as_expr(),X))%8==1
print('hard-quarter mod-8 norm controls:',c8)
