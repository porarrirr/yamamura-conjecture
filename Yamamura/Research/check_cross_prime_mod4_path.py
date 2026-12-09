from math import isqrt, lcm
import sympy as S

p = 19

def roots(h):
    mod = p**h
    out = []
    for a, d in [(7, 3), (17, 9)]:
        z = a
        for k in range(1, h):
            lifts = [z + t*p**k for t in range(p) if pow(z+t*p**k, d, p**(k+1)) == 1]
            assert len(lifts) == 1
            z = lifts[0]
        assert pow(z, d, mod) == 1
        out.append(z)
    return out

def prefixes(h, stop):
    mod = p**h
    a,b = roots(h)
    out = [(0,0)]
    x = y = 0
    for j in range(1, stop+1):
        u,v = j,0
        while u%p == 0:
            u //= p
            v += 1
        assert v < h
        c = p**(h-1-v)*pow(u,-1,mod)
        x = (x+c*pow(a,j,mod))%mod
        y = (y+c*pow(b,j,mod))%mod
        out.append((x,y))
    return out

def val(x):
    assert x
    v = 0
    while x%p == 0:
        x //= p
        v += 1
    return v,x%p

def leg(x,q):
    t = pow(x%q,(q-1)//2,q)
    return -1 if t==q-1 else t

def hard(n):
    k = n.bit_length()-1
    return n%2==1 and 6*2**k <= 4*n < 7*2**k

def prime(q):
    return q>=2 and all(q%d for d in range(2,isqrt(q)+1))

T3 = prefixes(3,1842+152)
expected = {96:[6,13,9,3,0,6,3,4,3,1,15,16,5,7,1,15,0,4,3],104:[18,6,18,2,7,18,6,13,15,3,17,14,10,13,2,1,10,2,15]}
for A, arr in expected.items():
    j = 0 if A==96 else 1
    assert [T3[B][j]//p**2 for B in range(19*A,19*(A+1))] == arr
    for B,t in zip(range(19*A,19*(A+1)),arr):
        assert val(T3[B][1-j])[0] == 1
        assert T3[B][j]%p**2 == 0
        if t: assert val(T3[B][j])[0] == 2
        else: assert T3[B][j] == 0
T4 = prefixes(4,34978)
square = {1828:[34736,34742,34743,34745,34747,34748],1840:[34961,34962,34964,34967,34971,34976,34977]}
for B, allowed in square.items():
    got=[]
    for C in range(19*B,19*(B+1)):
        a,b = T4[C]
        va,ua=val(a); vb,ub=val(b)
        assert (va,vb)==(3,1)
        if leg(ua*ub,p)==-1: got.append(C)
    assert got==allowed
for s,e,C,expect in [(3549,5,None,(2,1)),(726176031357,18,34736,(3,1)),(726134219001,18,34732,(3,1))]:
    n=s*s
    assert hard(n) and s%6==3 and s%19!=0 and 5*p**e<=n<6*p**e
    if C is None:
        B=n//p**(e-2)
        assert B==1836 and T3[B]==(1805,5833)
        assert tuple(val(z)[0] for z in T3[B])==expect
    else:
        assert n//p**(e-3)==C
        assert tuple(val(z)[0] for z in T4[C])==expect
        assert (leg(val(T4[C][0])[1]*val(T4[C][1])[1],p)==-1)==(C==34736)
# Independent exact small-band resultants and low-band endpoint checks.
x=S.symbols('x')
for m, a,b in [(1,1,1),(2,3,57),(3,13,69697),(4,103,1978957),(5,2299,34453406629)]:
    L=lcm(*range(1,m+1)); J=sum(L//i*x**(i-1) for i in range(1,m+1))
    assert [int(S.resultant(S.cyclotomic_poly(d,x),J,x)) for d in [3,9]]==[a,b]
for q in [11,13,19,73,103,829,27109,69697,2187379,40507]: assert prime(q)
assert 1978957==73*27109 and 34453406629==19*829*2187379 and 2299==11**2*19
for q,m,f in [(103,4,(x-46)*(x*x+13*x-18)),(2187379,5,(x-700621)*(x-258737)*(x*x-681175*x+728192))]:
    J=sum(pow(i,-1,q)*x**(i-1) for i in range(1,m+1))
    assert S.Poly(J-pow(m,-1,q)*f,x,modulus=q).is_zero
assert leg(13**2+72,103)==-1 and pow(46,3,103)==1 and 46!=1
q=2187379
assert leg(681175**2-4*728192,q)==-1
assert pow(258737,9,q)==1 and pow(258737,3,q)!=1
r=1093689
assert r==27*40507 and pow(700621,r,q)==1
assert all(pow(700621,r//ell,q)!=1 for ell in [3,40507])
print('PASS: 38 third-prefix cells (36 odd valuation), 38 fourth-prefix cells (13 local squares), 3 hard-square controls, 10 band resultants, exact endpoint factors and orders')
