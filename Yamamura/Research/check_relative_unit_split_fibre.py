#!/usr/bin/env python3
"""Exact finite-field moments, relative-unit marks and the actual 953² contact."""
from argparse import ArgumentParser
from hashlib import sha256
from math import isqrt
from pathlib import Path
from runpy import run_path

from flint import fq_default_ctx, nmod_poly
from sympy import isprime, primerange, primitive_root


def labels(p):
    """0 at 0; 1 at nonzero squares; 2 at nonsquares."""
    out = bytearray([2])*p
    out[0] = 0
    for j in range(1,p//2+1):
        out[j*j%p] = 1
    return out


def gen_upper(q,p):
    n = q*q
    for j in range(2,p):
        v = pow(j,(p-1)//n,p)
        if pow(v,q,p)!=1:
            return v
    raise AssertionError("No generator")


def coset_rows(q,p,z,C):
    H = [pow(z,q*j,p) for j in range(q)]
    ys = [pow(z,j,p) for j in range(q)]
    def row(t):
        return [C[(1-t*h)%p] for h in H]
    out = [row(t) for t in ys]
    bad = [j for j in range(1,q) if len(set(out[j]))==1]
    assert len(bad)%2==0 and all(q-j in bad for j in bad)
    k = (p-1)//(q*q)
    assert len(bad)<k and len(bad)//2 <= (k-1)//2
    assert all(0 not in v for v in out[1:])
    return H,out,bad


def global_moment(q,p,z,C):
    """Traverse all rational cosets at small primes, independent of bound."""
    g = int(primitive_root(p))
    H = [pow(z,q*j,p) for j in range(q)]
    t = 1
    total = invisible = 0
    for _ in range((p-1)//q):
        v = sum((1 if C[(1-t*h)%p]==1 else
                 -1 if C[(1-t*h)%p]==2 else 0) for h in H)
        total += v*v
        invisible += abs(v)==q
        t=t*g%p
    assert total==p-2*q and invisible*q*q<=total
    return invisible


def exact_controls():
    panels = exhaustive = 0
    for q in primerange(3,40):
        for k in range(2,42,2):
            p = k*q*q+1
            if not isprime(p):
                continue
            C = labels(p)
            z = gen_upper(q,p)
            H,_,bad = coset_rows(q,p,z,C)
            if p<=3000:
                global_moment(q,p,z,C)
                exhaustive += 1
            assert len(H)==q and len(set(H))==q
            panels += 1
    assert gen_upper(3,199)==180
    _,rows,bad=coset_rows(3,199,180,labels(199))
    assert bad==[1,2] and all(len(set(rows[j]))==1 for j in bad)
    q,p=3,199
    # The invisible parents here do not give actual upper contacts for F_9.
    assert all(sum((1 if i==0 else pow(i,-1,p))*pow(180,a*i,p)
                   for i in range(q*q+1))%p
               for a in range(1,q*q) if a%q)
    print("prime-field panels",panels,"full coset moment replays",exhaustive)
    print("genuine invisible relative parents at q=3,p=199 (not actual contacts)")


def extension_control():
    # ord_121(3)=ord_11(3)=5, so these primitive real parents
    # form one odd Frobenius/inversion orbit in residue size 243.
    q,p,f = 11,3,5
    K = fq_default_ctx(p,f,'a')
    g = K.gen()
    N = p**f
    assert g**(N-1)==1 and all(g**((N-1)//r)!=1 for r in (2,11))
    z = g**2
    H = [z**(q*i) for i in range(q)]
    def sign(t):
        return 0 if t.is_zero() else (1 if t**((N-1)//2)==1 else -1)
    total = 0
    bad = []
    for j in range((N-1)//q):
        t = g**j
        s = sum(sign(1-t*h) for h in H)
        total += s*s
        if abs(s)==q:
            bad.append(j)
    assert total==N-2*q and (N-1)//(q*q)==2<=2*f
    assert len(bad)<=1 and all(j%2 for j in bad)
    orbit = {(e*pow(p,j,q))%q for j in range(f) for e in (-1,1)}
    assert len(orbit)==q-1
    for j in orbit:
        assert {sign(1-z**j*h) for h in H}=={-1,1}
    print("nonprime field F_243: full moment and one real parent orbit")


def gcd_binary(a,b):
    while b:
        while a.bit_length()>=b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a,b=b,a
    return a


def exact_953():
    q,p,z,a = 953,9082091,6048412,3813
    assert all(q%d for d in range(2,isqrt(q)+1))
    assert all(p%d for d in range(2,isqrt(p)+1))
    assert p==10*q*q+1 and pow(z,q*q,p)==1 and pow(z,q,p)!=1
    C = labels(p)
    H,rows,bad = coset_rows(q,p,z,C)
    assert not bad
    Phi = (1<<q)-1
    for row in rows[1:]:
        signature = sum((c==2)<<j for j,c in enumerate(row))
        assert gcd_binary(Phi,signature)==1
    assert (a-1)%(2*q)==0
    def unit(t):
        return pow(t,-((a-1)//2),p)*(1-pow(t,a,p))*pow(1-t,-1,p)%p
    value = unit(z)
    norm = 1
    for h in H:
        norm = norm*unit(z*h%p)%p
    assert value==6057156 and C[value]==2 and norm==1
    assert pow(value,(p-1)//2,p)==p-1
    flips = sum(v!=rows[1][0] for v in rows[1])
    assert flips==483
    print("953² at p=9082091: all 476 real upper-parent fibres detect every nonuniform parity pattern")
    print("index",a,"unit",value,"nonresidue flips on contact fibre",flips)


def below_degree_953():
    # Any odd upper real-ideal valuation away from 2,q uses odd residue
    # degree and cannot have an order jump below n. Exhaust its subgroup.
    q = 953
    n = q*q
    g = 3
    phi = q*(q-1)
    assert pow(g,phi,n)==1 and all(pow(g,phi//r,n)!=1 for r in (2,7,17,953))
    h = 119
    gen = pow(g,phi//h,n)
    out = []
    residues = {pow(gen,j,n) for j in range(h)}
    assert len(residues)==h and all(pow(p,h,n)==1 for p in residues)
    for p in sorted(residues):
        if p<=2 or not all(p%d for d in range(2,isqrt(p)+1)):
            continue
        f = next(k for k in (1,7,17,119) if pow(p,k,n)==1)
        P = p
        while P*p<=n:
            P *= p
        b = n//P
        assert b<=f
        out.append((p,b,f))
    assert len(out)==10
    print("complete below-degree odd upper candidates (p,band,degree):",out)


def upper_gcd(q,p):
    n = q*q
    assert p>n
    a = [1]*(n+1)
    for j in range(2,n+1):
        a[j] = (-(p//j)*a[p%j])%p
    F = nmod_poly(a,p)
    C = nmod_poly([1 if i%q==0 else 0 for i in range(n-q+1)],p)
    return F.gcd(C)


def above_degree_953():
    """Exhaust odd-degree candidates strictly before the known 10n+1."""
    q = 953
    n = q*q
    reps = [pow(91378,j,n) for j in range(119)]
    rows = sorted((k*n+r,k) for k in range(1,10) for r in reps
                  if isprime(k*n+r))
    assert len(rows)==67
    contacts = []
    for p,k in rows:
        d = upper_gcd(q,p).degree()
        if d:
            contacts.append((p,k,d))
            print("below-known-witness contact",contacts[-1],flush=True)
    print("above-degree prefix q=953:",len(rows),"prime resultants:",contacts)
    return contacts


def split_full_contacts(q,p):
    """Exact Bluestein DFT on all n torsion roots using one convolution."""
    n = q*q
    assert p>n and (p-1)%n==0
    w = gen_upper(q,p)
    w_inv = pow(w,-1,p)
    step = pow(w,(n+1)//2,p)
    step_inv = pow(step,-1,p)
    x = y = 1
    invs = [1]*(n+1)
    for i in range(2,n+1):
        invs[i] = (-(p//i)*invs[p%i])%p
    invs[0] = (1+invs[n])%p
    left = [0]*n
    right = [0]*n
    for i in range(n):
        left[i] = invs[i]*x%p
        right[i] = y
        x = x*step%p
        y = y*step_inv%p
        step = step*w%p
        step_inv = step_inv*w_inv%p
    c = (nmod_poly(left,p)*nmod_poly(right,p)).coeffs()
    c += [0]*(2*n-len(c))
    return [(j,pow(w,j,p)) for j in range(1,n)
            if (int(c[j])+int(c[j+n]))%p==0]


def dft_controls():
    for q in (3,5,7,11):
        n = q*q
        for k in range(2,24,2):
            p = k*n+1
            if not isprime(p):
                continue
            w = gen_upper(q,p)
            got = split_full_contacts(q,p)
            assert got == [(j,pow(w,j,p)) for j in range(1,n)
                           if (1+sum(pow(w,i*j,p)*pow(i,-1,p)
                                     for i in range(1,n+1)))%p==0]
            assert len([j for j,r in got if j%q])==upper_gcd(q,p).degree()
    print("split convolution versus literal evaluation and direct GCD controls")


def forward_split_953(limit):
    n = 953**2
    count = 0
    for k in range(12,limit+1,2):
        p = k*n+1
        if not isprime(p):
            continue
        contacts = split_full_contacts(953,p)
        count += 1
        if contacts:
            print("new forward split contacts",k,p,contacts,flush=True)
    print("forward fully split prefix checks:", count, "multiplier bound",limit)


def pinned_953(path):
    assert sha256(path.read_bytes()).hexdigest() == (
        "8a2a859f72d814fb0eacb63da43c73b02bbd3afbee081a7993d369702f320bba")
    run_path(str(path))["main"]()


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--pinned-953",type=Path)
    parser.add_argument("--above-953",action="store_true")
    parser.add_argument("--dft-953",action="store_true")
    parser.add_argument("--forward-split-953",type=int)
    args=parser.parse_args()
    exact_controls()
    extension_control()
    exact_953()
    below_degree_953()
    dft_controls()
    if args.dft_953:
        assert [r for _,r in split_full_contacts(953,9082091)]==[6048412]
        print("independent split-convolution 953² singleton replay passed")
    if args.pinned_953 is not None:
        pinned_953(args.pinned_953)
    if args.above_953:
        above_degree_953()
    if args.forward_split_953 is not None:
        forward_split_953(args.forward_split_953)
