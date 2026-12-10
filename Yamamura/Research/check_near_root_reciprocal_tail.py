"""Exact controls for the reciprocal tail of the actual near-root band."""

from collections import Counter
from math import gcd, isqrt
import argparse
import resource
import time

from sympy import Poly, Symbol, isprime, nextprime, n_order

X = Symbol("X")


def P(a, p):
    return Poly(a, X, modulus=p)


def geom(n, p):
    return Poly.from_list([1]*n, X, modulus=p) if n else P(0,p)


def logpoly(t, p):
    return Poly.from_list([pow(j,-1,p) for j in range(t,0,-1)]+[0], X, modulus=p)


def tailpoly(b, t, p):
    return Poly.from_list([pow(t+1+j,-1,p) for j in range(b-1,-1,-1)], X, modulus=p)


def reverse(f, d):
    return Poly.from_list([int(f.nth(i)) for i in range(d+1)], X, modulus=f.get_modulus())


def power(a, n, f):
    u = P(1, f.get_modulus())
    while n:
        if n & 1:
            u = (u*a).rem(f)
        a = (a*a).rem(f)
        n //= 2
    return u


def geometric_mod(n, f):
    p = f.get_modulus()
    u,v,h,j = P(1,p),P(0,p),P(X,p),P(1,p)
    while n:
        if n & 1:
            u,v = (u*h).rem(f),(v+u*j).rem(f)
        h,j = (h*h).rem(f),(j+h*j).rem(f)
        n //= 2
    return v


def euler(v,p):
    if not v % p:
        return 0
    return 1 if pow(int(v)%p,(p-1)//2,p)==1 else -1


def unit(n,f):
    if f.degree() == 0:
        return 1
    return int(f.monic().resultant(geometric_mod(n,f))) % f.get_modulus()


def check_companion(Q,b,t,p):
    x=P(X,p)
    assert x*Q.diff()+(t+1)*Q == geom(b,p)
    J=Q.gcd(x**(p-1)-1)
    c=(x**(p-1)-1).exquo(J)
    R=Q.exquo(J)
    S=geom(t,p)
    E=c*S-R*x**t
    assert E and E.degree() == p+t-2-J.degree()
    roots=[a for a in range(1,p) if Q.eval(a)%p==0]
    assert len(roots) == J.degree()
    assert all(not E.eval(a)%p for a in roots if a!=1)
    assert (2*len(roots)+1 <= p+t)
    assert E.gcd(J).degree() == len(roots) - (1 in roots)  # exact equality unnecessary
    return J


# T=P/Q, L_p(T)=U^p L_p, U=+1, -1/X or -1/(1-X).
# Every pair away from T's poles is checked by direct exact arithmetic.
def transformations(p):
    return [(P(a,p),P(c,p),P(u,p),P(v,p)) for a,c,u,v in [
        (1-X,1,1,1), (1,X,-1,X), (1,1-X,-1,1-X),
        (X-1,X,-1,X), (X,X-1,-1,1-X)]]


def rational_num_eval(f,a,c):
    # c^deg f * f(a/c) without a division.
    p=f.get_modulus()
    out,den_power=P(0,p),P(1,p)
    for coeff in f.all_coeffs():
        out=out*a+den_power*coeff
        den_power*=c
    return out


def check_symmetries(Q,L,t,p, verify_full, check_all_gcd=True):
    x=P(X,p)
    H=logpoly(t,p)
    one=P(1,p)
    fixed=[]
    xp=power(x,p,Q)
    for a,c,u,v in transformations(p):
        if verify_full:
            # L has degree p-1 and v is either 1 or a linear multiple of c.
            # Clear denominators without evaluating a degree-p rational polynomial in two variables.
            f = rational_num_eval(L,a,c)
            assert f*v**p == L*u**p*c**(p-1)
        g=Q.gcd(xp*c-a)
        g=g.exquo(g.gcd(x*(x-1)))
        # On the Frobenius graph, U(X)^p=U(T(X)); after clearing c^t.
        d = rational_num_eval(H,a,c)
        va = rational_num_eval(v,a,c) if v.degree() else v
        ua = rational_num_eval(u,a,c) if u.degree() else u*c**v.degree()
        if a == 1-X and c==one:
            assert va==one and ua==one
        short = d*va-H*ua*c**t
        assert short and short.degree() <= (t if a==1-X and c==one else 2*t+1)
        if check_all_gcd:
            assert g.gcd(short)==g
        fixed.append(g.monic())
    return fixed


def check_repeat(Q,b,t,p):
    x=P(X,p)
    J=Q.gcd(Q.diff())
    assert J.gcd(J.diff()).degree()==0
    R=Q.exquo(J**2)
    assert R.gcd(R.diff()).degree()==0 and R.gcd(J).degree()==0
    assert J.gcd(geom(b,p))==J
    assert J.gcd(power(x,p,J)-power(x,t+1,J))==J
    return J,R


def exact_fixture(s,p):
    n=s*s
    h=p-s
    assert p%2 and 0<h<p and isprime(p) and 2*h<=p
    b=n//p
    t=p-1-b
    assert b==p-2*h+h*h//p and t==2*h-1-h*h//p
    Q=tailpoly(b,t,p)
    K=Poly.from_list([b*pow(j,-1,p) for j in range(b,0,-1)],X,modulus=p)
    x=P(X,p)
    # Inversion and scale: reciprocal form of the actual forward K_b.
    assert reverse(Q,b-1).monic()==K
    J=Q.gcd(geom(p-1,p)*(x-1))  # gcd with X^(p-1)-1
    squareful,R=check_repeat(Q,b,t,p)
    mono=Q.monic()
    alpha_prod=int(mono.nth(0))*((-1)**mono.degree())%p
    raw=unit(n,Q)
    val=unit(n,K)
    assert val==raw*pow(alpha_prod,1-n,p)%p
    if val:
        assert euler(val,p)==euler(unit(n,R),p)
    lower_torsion=Q.gcd(power(x,s,Q)-1)
    assert lower_torsion.gcd(power(x,p,Q)-power(x,h,Q))==lower_torsion
    full_torsion=Q.gcd(power(x,n,Q)-1)
    full_torsion=full_torsion.exquo(full_torsion.gcd(x-1))
    assert (val==0)==bool(full_torsion.degree())
    if isprime(s):
        assert squareful.gcd(full_torsion).degree()==0
        if n_order(h,s)==s-1:
            assert not full_torsion.degree() and val
    packets=[J]+check_symmetries(Q,logpoly(p-1,p),t,p,False)
    left=Q
    degs,signs=[],[]
    for packet in packets:
        factor=left.gcd(packet**2)
        left=left.exquo(factor)
        degs.append(factor.degree())
        signs.append(euler(unit(n,factor),p))
    signs.append(euler(unit(n,left),p))
    assert euler(val,p)==prod(signs)
    return (val,euler(val,p),J.degree(),squareful.degree(),full_torsion.degree(),tuple(degs),tuple(signs))


def prod(seq):
    val=1
    for a in seq:
        val*=a
    return val


def q3(n):
    k=n.bit_length()-1
    return 6*2**k<=4*n<7*2**k


def panel(bound):
    rows, statuses, first = 0,Counter(),{}
    for s in range(3,bound+1,2):
        if not q3(s*s):
            continue
        p=int(nextprime(s))
        for _ in range(3):
            b=s*s//p
            if p>=2*s or b<2 or p-1==b:
                break
            f=exact_fixture(s,p)
            rows+=1
            statuses[f[1]]+=1
            first.setdefault(("all",f[1]),(s,p,f))
            if isprime(s) and n_order(p-s,s)==s-1:
                first.setdefault(("primitive",f[1]),(s,p,f))
            if f[-1][:-1]==(1,)*6:
                first.setdefault(("exceptional packets positive",f[1]),(s,p,f))
            p=int(nextprime(p))
    return rows,dict(statuses),first


def step_monomials(states,p):
    out=Counter()
    for (i,j,k),v in states.items():
        if i:
            out[i+1,j,k]+=i*v
            out[i,j,k]-=i*v
        if j:
            out[i,j-1,k+1]+=j*v
            out[i+1,j-1,k]-=j*v
    return {u:v%p for u,v in out.items() if v%p}


def kernel_vector(cols,p):
    # Each column is a vector of the cleared polynomial coefficients.
    basis={}
    for i, col in enumerate(cols):
        v=col[:]
        recipe={i:1}
        for j,(base,expr) in sorted(basis.items()):
            f=v[j]
            if f:
                v=[(x-f*y)%p for x,y in zip(v,base)]
                for k,e in expr.items():
                    recipe[k]=(recipe.get(k,0)-f*e)%p
        if not any(v):
            return recipe
        j=next(k for k,w in enumerate(v) if w)
        inv=pow(v[j],-1,p)
        basis[j]=([w*inv%p for w in v],{k:e*inv%p for k,e in recipe.items()})
    raise AssertionError("no kernel vector")


def check_auxiliary(p,t,num,den):
    # Conservative exact dimensions rather than asymptotic optimization.
    A,B,C,M=17,3,3,2
    k=max(num.degree(),den.degree())
    assert A*B < p and M*(A+t*B+(k+1)*(C+M)) < A*B*C
    x=P(X,p)
    L=logpoly(p-1,p)
    H=logpoly(t,p)
    monomials=[(i,j,z) for i in range(A) for j in range(B) for z in range(C)]
    polys=[]
    for mono in monomials:
        states={mono:1}
        values=[]
        for order in range(M):
            clearance=C+order-1
            f=sum((x**i*H**j*num**l*den**(clearance-l)*v
                   for (i,j,l),v in states.items()),P(0,p))
            assert f.degree() <= A+C+order-2+t*(B-1)+k*clearance or not f
            values.append(f)
            states=step_monomials(states,p)
        polys.append(values)
    ds=[max(f[o].degree() for f in polys) for o in range(M)]
    vecs=[[int(f[o].nth(j))%p for o in range(M) for j in range(ds[o]+1)] for f in polys]
    recipe=kernel_vector(vecs,p)
    assert any(recipe.values())
    psi=sum((x**(i+p*k)*L**j*recipe.get(m,0)
             for m,(i,j,k) in enumerate(monomials) if recipe.get(m,0)),P(0,p))
    assert psi
    # Root candidates from the graph over the algebraic closure (not just F_p).
    G=(L-H).gcd(x**p*den-num)
    G=G.exquo(G.gcd((x*(x-1)*den)**p)).sqf_part()
    assert not psi.rem(G**M)
    return psi.degree(),G.degree()


def check_nonvanishing():
    from math import comb, factorial
    counts=0
    for p in (5,7,11,13,17,23):
        for A in range(1,p):
            for B in range(1,p):
                N=A*B
                if N>=p:
                    break
                xs=[(i,j) for i in range(A) for j in range(B)]
                matrix=[[comb(k,j)*factorial(j)*pow((-i)%p,k-j,p)%p if k>=j else 0
                         for k in range(N)] for i,j in xs]
                # Jet matrix determinant (integer -> finite field).
                basis={}
                for row in matrix:
                    for j,base in sorted(basis.items()):
                        row=[(v-row[j]*w)%p for v,w in zip(row,base)]
                    j=next(k for k,w in enumerate(row) if w)
                    basis[j]=[v*pow(row[j],-1,p)%p for v in row]
                assert len(basis)==N
                counts+=1
    return counts


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--bound",type=int,default=100)
    args=parser.parse_args()
    start=time.monotonic()
    checks=0
    # All bands p=5,...,67 with 1 <= t <= p-3.
    for p in range(5,68):
        if not isprime(p):
            continue
        L=logpoly(p-1,p)
        x=P(X,p)
        assert (x*x-x)*L.diff()==x**p-x
        assert L.compose(1-x)==L
        assert reverse(L,p)==-L
        for t in range(1,p-2):
            b=p-1-t
            Q=tailpoly(b,t,p)
            assert x**(t+1)*Q==L-logpoly(t,p)
            check_companion(Q,b,t,p)
            check_repeat(Q,b,t,p)
            check_symmetries(Q,L,t,p,t==1)
            checks+=1
    print("All-band exact controls:",checks,flush=True)
    p=101
    aux=[check_auxiliary(p,t,P(a,p),P(c,p)) for t,a,c in [
        (2,X,1),(2,X**3,1),(2,X-1,X),(3,X+2,2*X+1),(3,-17-X,1)]]
    assert aux[-1][1]>=2
    print("Auxiliary pairs (nonzero degree, target-root degree):",aux,
          "jet ranks:",check_nonvanishing(),flush=True)
    for ss,pp,residual,sign in [(41,43,17,1),(41,47,9,1),(41,53,47,1),(59,67,66,-1)]:
        assert q3(ss*ss)
        data=exact_fixture(ss,pp)
        assert data[:2]==(residual,sign)
        if pp in (47,67):
            assert n_order(pp-ss,ss)==ss-1
            assert data[2:5]==(0,0,0) and data[5]==(0,)*6
    assert [int(nextprime(q)) for q in (41,43,47)]==[43,47,53]
    print("Actual Q3 near-root controls:",panel(args.bound),flush=True)
    print("seconds, peak RSS KiB:",time.monotonic()-start,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__=="__main__":
    main()
