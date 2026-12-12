# Factorization-free cross cuts by modular anchor splitting

Refutation research for #1 (target exploration). Complements the
ramified audit of #846 and tensor cuts of #848 at n=231². The unresolved
auxiliary question is whether the entire odd collision set is locally
square and has two Hasse products (-,+). A cut for **different**
conductors does not rule out two contacts within the target conductor.

## Lift the sole actual contact using two jets

Write W=Res(G,A), and J_H=[T]Res(G,A+TH), where G is monic and A
is the actual LCM-cleared harmonic polynomial. Let M>1 divide |W|.
Assume G is separable modulo every prime of M and gcd(J_1,M)=1.
Then the unique contact lifts through the **full powers in M**,
and its value in Z/M is

    r = J_X/J_1 mod M;   G(r)=A(r)=0;   J_H/J_1 = H(r) mod M.

Proof. Work in an unramified splitting ring at each p dividing M
(or adjoin the roots with unit differences by Hensel). The determinant
is the product of A(z), and J_H is the weighted sum of products
with one factor omitted. Thus exactly one factor is nonunit,
since zero or at least two contacts would contradict W or J_1.
Its root is Frobenius fixed and lifts to Z_p; its critical value has
valuation v_p(W), because all other critical values are units.
Modulo the p-primary part of M only the term omitting that root
survives. Divide by the unit J_1 and patch congruences. In particular
a higher power dividing W requires no additional jets or prime
factorization. This is not a root-extraction rule when J_1 is a
nonunit, e.g. a same-packet double contact.

## Cut a target packet without forming its large integer norm

Take M the unramified part of a known anchor norm. The target
residue W_d mod M suffices: gcd(M,W_d mod M)=gcd(M,W_d).
The Sylvester determinant specializes to any coefficient quotient
with its **original sizes**, even if A drops degree. The #848
integral tensor norm computation has no coefficient divisions, so
componentwise reduction modulo M throughout it is also valid.
It avoids GCDs or inversions inside a polynomial factorization
over the composite ring, and keeps all coefficients bounded by
M during the descent. The convolution uses exact integer polynomial
multiplication ([FLINT](https://flintlib.org/doc/fmpz_poly.h)) and
then reduces coefficients. A preliminary attempt to set up a
general modular-polynomial context for the giant unfactored modulus
did not reach the first multiplication within the test wait; the
division-free integer kernel does not need that context.

For the order-3 anchor, the lifted contact x satisfies
x²+x+1=0 and 2x+1 is a unit (its square is -3). If d=9m with
3∤m, decompose the tensor over Z/M via

    Φ_9(S) = (S³-x)(S³-x²).

The factors are comaximal, since x-x² is a unit. Let X=SY with
S a primitive ninth-root coordinate and Y an order-m coordinate,
using the CRT identification of roots. For each of the two values
c=x,x², group the nine S-sections of A(SY) into three by S³=c.
For their values U,V,W in the order-m algebra, the cubic relative
norm is

    U³ + c V³ + c² W³ - 3c U V W.

This is the determinant of multiplication by U+SV+S²W in the
basis 1,S,S². For d=3m simply substitute x or x² on the order-3 axis.
The orientation determinants give the two orientation norms after descending the m-coordinate, and their product is
W_d mod M. For d=53361 the resulting polynomial operations
begin in conductor 5929 instead of 17787 in the unsplit cubic
calculation. The original giant W_d and J_d are not produced.

For a prime-order anchor q and gcd(q,M)=1, the recovered primitive
root x produces all q-1 branches
S^q=x^j at conductor q², since all distinct q-th roots have unit
differences at every surviving prime. No claim is made that the
general q-branch algorithm is faster for arbitrary moduli.

## Exact actual normalization and controls

At n=53361 the order-3 unramified anchor modulus is 153943 bits.
The weighted jets independently recover the cubic splitting root
and agree with solving the linear remainder of A modulo Φ_3.
Exact order-7 and order-21 jets also reconstruct the observed
collision roots modulo 43 as 35 and 15, of respective orders 7 and
21. Their full prime-to-n cross GCD is 43; extracting the roots did
not require factoring either norm.

The modular cuts prove that no prime p not dividing n divides both
W_3 and W_d, with no prime bound, at the six previously omitted
target conductors 1089, 1617, 2541, 4851, 7623 and 17787. More precisely
gcd(M,W_d mod M)=1 in each case, for the same exact M with SHA-256
`30662f810beab1831448eb14f99f48df0f12dd4e1f3a862b6a7ba01547bbbba4`.
The residue digests (unsigned big endian) are:

| d | SHA-256 of target norm residue |
|---:|---|
|1089|6bdd3141b87509a720d5e9590a0fc886088e3c373e5c9e205b769442958e5207|
|1617|626dd095456bb8c19c8aea030d31a2dd9f3afccfccd5f4e2a1d69a02ee8c9f19|
|2541|683742c837382255e451acf4d504db453ea906c1162b4eafafefb288335e7e79|
|4851|76b86b849280e9b6327b7f2d0a8e7994f10c25f803862ad078df272b1ab9e451|
|7623|601b20c67e8d3b634582935e78689712f5e39dea71bee19a3790e2d20f917816|
|17787|56d2d42d2b4c710a20a887d29ce89fa5d2dcf9df5a7bfbba0e7220d520836215|

The same code finds the **nonunit** GCD 43 in the order-7 vs
order-21 positive control. Each packet has depth one there.
This does not remove the collision at 43.

The finite controls compare 35 modular residues against exact
integer resultants for both tame/wild and split/mixed conductors
under non-squarefree composite moduli, plus four split-vs-unsplit
checks (tame and cubic). Lean checks fixed-size resultant base change, the
integer GCD cut, the unit condition, the polynomial split identity
and the prime-power weighted-jet identity; the jet lifting and tensor arguments above are paper
proofs, and large arithmetic is checked in Python/FLINT.

Replay with the SHA-256-pinned tensor helper from #848:
```sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
curl -fLsS https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/623363f23b00f41cfdc1ba65fb51883cb81a3daa/Yamamura/Research/check_tensor_cyclotomic_collision_cuts.py -o /tmp/tensor848.py
python3 Yamamura/Research/check_modular_collision_cut.py --tensor /tmp/tensor848.py --targets 1089 1617 2541 4851 7623 17787
```

The optional smaller-root screen and independent ramified control
are described in [the failure note](../failures/bounded-smaller-collision-anchors.md).
For the optional screen, fetch
`Yamamura/Research/check_ramified_collision_radicals.py` from #846
at `7867061406ef5363af8d8d06edb67614e682f05e`, and pass its path
as `--ramified`. No third-party library is needed beyond the
listed dependencies.

The first three new cuts and controls took 99.1 s and 667156 KiB
peak on Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14.0. The 17787
cut took 483.4 s. The attempt at 53361 was interrupted before the
first oriented cubic returned; no result for 53361 or 5929 is claimed.

The remaining task is the **whole** collision support, especially
the large packet's internal norm/jet GCD and its cross GCDs with
the other omitted anchors. Proving that every collision prime is
among 3,11,43 would make the local data of #846 an actual all-site
counterexample to the auxiliary exclusion, not to Yamamura.
