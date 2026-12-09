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

## Kernel-checked simultaneous branch and general 5|s endpoint

The additional `ElevenFifthLinearCubeEnd.discr_nonsquare_fifth_of_five`
removes the restriction 3∤s. If 3|s, factor the geometric polynomial
exactly as Φ3(X) G_(n/3)(X³). Coprimality after removing the lifted
order-five root gives valuation one for the non-Φ3 resultant.
The Φ3 factor is an integral quadratic norm a²−ab+b²; its 11-adic
valuation is even, using the anisotropic residue form and division
by 11. Nonvanishing uses exact #132/#143 irreducibility artifacts
(JordanPrimeInterval blob 38d6e7ba21368be4ab7b44faae498e1a5484bfa5
and LongPrimeLocalDegree blob cf9143d2457e6fccc368c911c64f4226a6dcb566).
The explicitly checked s=10035 example has both singular factors.
This proves the actual discriminant nonsquare for **every** eligible
odd s with 5|s, 11∤s across band five. The cube-only unit
classification (3|s, 5∤s) remains at paper-plus-exact-computation
level here, not a theorem used by this endpoint. Whole-project
Lean verification passed 6740 jobs, all replays, and 8 unit tests.

## Optional symmetric-group connection

With exact #117 e5a1731966538a1850e8a373952104946b1224af
(DiscriminantGaloisBridge blob f14cd97c58f4fe51f23752f08271e06217312967)
and #132 f052c6636c8086126981e89080c6bbb47b9a94ee
(JordanPrimeCycle blob ee0e59f5ba9b343f3682be45e200343cefa2e1e2)
added to this checkout, save the following as
Yamamura/Research/ElevenFifthGalReplay.lean.
`lake build Yamamura.Research.ElevenFifthGalReplay` passed 6785 jobs
and `lake env leanchecker --verbose Yamamura.Research.ElevenFifthGalReplay`
exited 0. Only the three standard axioms propext, Classical.choice,
and Quot.sound are used. This does not add a global result declaration.

~~~lean
import Yamamura.Research.ElevenFifthLinearCubeEnd
import Yamamura.Research.LongPrimeLocalDegree
import Yamamura.Research.JordanPrimeCycle
import Yamamura.Research.DiscriminantGaloisBridge

open Polynomial Yamamura Yamamura.Research

private theorem irreducible_large {n : ℕ} (hn : 12 ≤ n) :
    Irreducible (truncatedLog n) := by
  obtain ⟨p, q, hp, hq, hpq, hp1, hp2, hq1, hq2⟩ :=
    JordanPrimeInterval.exists_two_primes_mid n hn
  exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes
    n p q hp hq hpq hp1 hp2 hq1 hq2

private theorem alternating_large {n : ℕ} (hn : 12 ≤ n) :
    DiscriminantGaloisBridge.alternatingRoots (truncatedLog n) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog n)).range := by
  classical
  have hn0 : 0 < n := by omega
  have hd := LongPrimeLocalDegree.truncation_natDegree hn0
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) (irreducible_large hn) (hd.symm ▸ (by omega : 8 ≤ n)) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  have hb' : n < 2*p := hd ▸ hb
  have hf' : p+3 ≤ n := hd ▸ hf
  obtain ⟨x, _, hdegree⟩ :=
    LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb'
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree (truncatedLog n)
    (irreducible_large hn) x hdegree

theorem yamamura_fifth_band_of_five (s e : ℕ)
    (he : 1≤e) (hs : s%2=1) (h5 : 5∣s) (h11 : s%11≠0)
    (hlo : 5*11^e≤s^2) (hhi : s^2<6*11^e) :
    Nonempty ((truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  have h11e : 11≤11^e := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<(11:ℕ)) he)
  have hn : 12≤s^2 := by omega
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) (ElevenFifthLinearCubeEnd.discr_nonsquare_fifth_of_five s e he hs h5 h11 hlo hhi)
    (alternating_large hn)

#print axioms yamamura_fifth_band_of_five
~~~

## Kernel-checked nonsquare unit for a singular cube pair

`ElevenFifthCubeEnd.discr_nonsquare_fifth_cube_unit` now proves the
actual rational discriminant nonsquare for (3\mid s), (5\nmid s),
(11\nmid s), odd s in band five, with
`b ∈ {0,1,2,3,5,6,9,10}` and `e ≥ 2`.
The proof does not infer the divided unit from a zero resultant
modulo 121. It first evaluates the true cleared polynomial as a
linear remainder modulo the monic cube-root polynomial, then
divides **both integral coordinates** by 11 before computing their
norm. The complementary resultant reduces to the nonzero square
`c^(n-3) · J(4)^2 · (n/3)^2` modulo 11; here
`J=G_(n/3)(X³)`. A square rational discriminant would then
force a square residue after removing the integer square factor
121, contradicting the finite checked table.

`ElevenFifthCubeEnd.hard_example_10041` proves nonsquareness at
`n=10041²=100821681`, which is in the third dyadic quarter above
the finite range of #250. Together with the existing 5-divisible
endpoint, the nonsquare cases in the unramified classification now
all concern kernel-checked statements of the true discriminant.
The converse local-square cases remain paper calculations and
give no global conclusion. Ramified degrees are addressed
separately in #372.
