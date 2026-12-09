# Complete unramified fifth-band square classes at 11 for odd square degrees

Let n=s², s odd, 11∤s, and let e≥1 satisfy 5q≤n<6q, q=11^e.
Write b=floor(n/(q/11))−55 (0≤b≤10), and let I_j be 1 when j|s and
0 otherwise, for j=3,5. Put A=11^e F_n and H_j=Σ_(i=1)^j X^i/i.
The local square class of the **actual** rational discriminant is:

    v_11(disc(F_n)) = I_5+2I_3−e(n−1),
    χ(normalized unit) = χ((−L_b)^(I_5) N_b^(I_3)),

where χ is the Legendre symbol at 11, and L,N are the nonzero rows
below, indexed by b=0,1,…,10.

| Case | L_b | N_b |
|---|---|---|
| e≥2 | 4 8 5 8 6 4 1 8 5 9 8 | 10 6 10 6 9 10 7 4 4 6 10 |
| e=1  | 5 9 6 9 7 5 2 9 6 10 9 | 3 9 3 6 6 3 9 9 1 9 3 |

In fact the fifth band at e=1 contains no odd square. For e≥2 the
classification is:

- If 5|s, the valuation is odd, regardless of 3|s and the next digit.
- If 5∤s and 3|s, the valuation is even, and the unit is nonsquare
  exactly for b in {0,1,2,3,5,6,9,10}.
- If neither 3 nor 5 divides s, the local class
  is square. The local-square cases say nothing about rational squares.

This is beyond the leading-residue obstruction in #353 and treats
the distinct p=11 case rather than the p=19 calculation of #256/#272.
The general first order split formula in #248 is consistent with the
order-five calculation, but does not settle the unramified nonsplit
cube factor and its total complementary norm here.

## First division by 11, including the nonsplit factor

The reduction of A is H_5(X)^q, with

    H_5(X) = X (X−4)^2 (X²+X+1) / 5  over F_11.

All nth roots lie in an unramified extension of Q_11 and reduce to
distinct roots because 11∤n. The singular critical roots are therefore
just the lift of 4 if I_5=1 and the two cube roots if I_3=1.
At any such root z, the first two layers are exactly

    A(z) = H_5(z^q)
           +11 Σ_(1≤j≤55+b,11∤j) z^(j·q/11)/j
           +11·1_(e=1)                           mod 121.

This follows term by term by retaining only indices with valuation
e or e−1 (and keeping the constant if e=1).

At the order-five lift z≡81 mod 121, Frobenius fixes z. The five complete
11-blocks in the second sum cancel by 1+4+4²+4³+4⁴=0 in F_11. The
tail is H_b(4). H_5(81)≡H_5(4)≡44 mod 121, because H_5'(4)=0 mod 11.
Thus L_b=4+H_b(4)+1_(e=1) mod 11.

At a primitive cube root z, put w=z^(q/11). Then z^q=w^(-1), and
H_5(w)=11(−1/30+w/20) by w²+w+1=0. In the five complete blocks
the powers w^(11v), v=0,…,4, sum to 1+w^(-1). The tail starts
at power w^55=w. The first order coefficient is therefore

    U_b(w) = −1/30+w^(-1)/20 + (1+w^(-1)) H_10(w)
             + w H_b(w) + 1_(e=1)               in F_121.

Its norm is N_b. Both Frobenius orientations give the same norm.
For U_b=a+c w use the explicit norm a²−ac+c². The table shows all
three possible singular root values have valuation exactly one;
in particular no unverified higher cell remains.

## Nonsingular product and the actual discriminant

Over the unramified extension, take the product of the H_5 values
at nonidentity nth roots other than the singular roots. Its residue
lies in F_11, as does the square root of the repeated-factor product
(the omission set is Frobenius-invariant). The 1/5 factor is a
square, and the product of the X factors is 1 or 4^(-1), hence square.

The product of the cube factor over all these roots *before removing
the order-five root* is 1 if 3∤s: evaluate G_n at the two cube roots.
If 3|s, remove those two roots, differentiate G_n at them and divide
by their difference. The cube product is then

    G_n'(w) G_n'(w²)/((w−w²)(w²−w)) = n²/9,

since G_n'(w)=n w^(-1)/(w−1), and the two denominator products each
equal 3. Thus this factor is initially a nonzero square. Removing
the order-five root divides it by (4²+4+1)≡−1, a nonresidue. This
accounts for the (−1)^(I_5) character of the entire complementary
product. Taking its q-th power does not change its F_11 residue.

The discriminant identity for n=s² odd is
disc(F_n)=n·q^(−(n−1))·∏_(z^n=1,z≠1) A(z). The prefactor is a rational
square, 11∤n. The preceding product gives both the valuation and the
normalized unit. This proves the class formula without assuming
cyclotomic norm factors are coprime.

## Independent controls and hard examples

The Python replay uses an unblocked sum modulo 121 for both orientations
and a separate exact quotient multiplication determinant for the
complementary resultant. Its --full mode evaluates every coefficient
index for selected small degrees, not just the active indices. The
large cases use only the two active layers and the degree-at-most-eight
quotient needed to remove the singular factors.

At e=7 and dyadic index k=26, examples above the previously checked
finite hard block are:

| s | n | b | v_11(disc)+e(n−1) | unit sign |
|---:|---:|---:|---:|---:|
| 10035 | 100701225 | 1 | 3 | −1 |
| 10041 | 100821681 | 1 | 2 | −1 |
| 10227 | 104591529 | 4 | 2 | +1 |
| 10037 | 100741369 | 1 | 0 | +1 |

Scope remains the fifth band with 11∤s. Ramified 11|s and arbitrary
hard degrees require other arguments. The Lean arithmetic module
verifies the exact two tables; the local-square-class argument
above specifies all remaining formal integration obligations.

The standalone `PrimeSquareModularResultant.lean` verifies a reusable
split singular-factor bridge at any prime p: factor the geometric
polynomial modulo p² at the lifted root, use the nonzero p-divisible
evaluation there, and certify the complementary resultant is a unit
by coprimality after reduction modulo p. Then the integer scaled
resultant cannot be square. This bridge does not by itself formalize
the cube-root normalized unit or assert the local arithmetic
hypotheses for the actual polynomial.

~~~sh
lake exe cache get Mathlib.RingTheory.Polynomial.Resultant.Basic Mathlib.Tactic
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
python3 Yamamura/Research/check_eleven_fifth_singular.py --full
~~~

## Kernel-checked actual split-only endpoint

`ElevenFifthLinearEval.cleared_eval81_eq` identifies the actual integer
cleared polynomial modulo 121 at the order-five lift 81 with the
complete checked two-layer prefix, up to a unit. The omitted
indices vanish by the factorization of the lcm divided by each
index, not by a heuristic cutoff. In
`ElevenFifthLinearEnd.discr_nonsquare_fifth_of_five_not_three` the
reduced cofactor is coprime to all factors of the leading polynomial:
the root 4 is a simple critical root, and the cube factor does not
divide the geometric polynomial when 3 does not divide s. The
prime-square modular criterion gives the true rational discriminant
nonsquare for every odd root s with 5|s and 3,11 not dividing s in
this band, including the explicit hard example
n=10045²=100902025, e=7, k=26. The simultaneous singular cube cases
and the normalized cube-unit criterion are still at paper level here.

Added exact dependencies: the eight Lean files above this endpoint
are copied without modification from #353, exact head
e6f75612d3d9b33ce98bba3976514091c596d53a, with its pinned #347/#350/#202/#106/#124 sources.
The target's definition is unchanged. Full verification passed with
6648 Lake jobs and all source checks and kernel replays.
