# Actual local square classes for shallow split towers

This Lean 4.36 formalization continues #329 and #330 under #1. It applies
to the immutable truncated logarithm in Yamamura/Target.lean, not a
surrogate polynomial. It does not select a route for the full conjecture.

For an odd prime p, a fully split seed S (as in SplitTowerOrbit.Seed),
and N=m p^r with r≥2 and N≡1 (mod 4), the actual discriminant in Q_p
has the exact square class of

    m * p^(-r(N-2)) * ∏_{i≠identity} H_m(S.root i).

The hypotheses on the seed require m<p, m dividing p−1, an identity
harmonic unit, and each nonidentity harmonic value nonzero modulo p².
The displayed product is in the p-adic integers. The theorem
SplitTowerSquareClass.discriminant_squareClass_split_shallow returns a
nonzero square multiplier, not just a one-way nonsquare condition.

The ramified precision from #309 bounds each nonidentity perturbation
by the p-adic norm of p². The scalar agrees with its harmonic seed
modulo p². Above the identity the analogous precision is p.
The actual normalized critical resultant is therefore strictly
closer to the harmonic reference product than the norm of that product.
Its quotient with the reference is a square by Hensel at 1; this is
proved over Q_p, not in the algebraic closure. The q-th powers of the
nonidentity factors and the q−1 identity factors simplify in square
classes for q=p^r odd. The exact rational resultant-to-discriminant
scale is retained.

For m=81 and p=2917, SplitSeed2917Padic lifts the #330 table by Hensel,
retaining its second digit at every root. There is exactly one singular
row (56); its normalized unit is 2547. After removing this p factor
and multiplying the nonidentity units by 81, the residue is 1160.
It is a nonsquare since its 1458th power in F_2917 is −1.
For odd r, the remaining power of p in the discriminant's square class
is even, so this unit obstructs squareness. For even r the valuation
parity already obstructs it. Thus SplitTower2917Discriminant.nonsquare
proves the rational discriminant is not a square for **every** r≥2.
The exponent r=1 is outside this proof. These hypotheses do not imply a
witness exists for an arbitrary odd square degree.

## Reproduce

~~~sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
lake env leanchecker --verbose Yamamura.Research.SplitTowerSquareClass
lake env leanchecker --verbose Yamamura.Research.SplitTower2917Discriminant
~~~

## Optional all-exponent Galois replay

Use a disposable checkout and restore the four pinned companion files
in [p37-tower-symmetric-replay.md](p37-tower-symmetric-replay.md). They
come from #117, #132 and #143, not this PR's default checkout. Verify
the listed blobs, then save the following code as
Yamamura/Research/Split2917AllSymmetricReplay.lean.

~~~sh
lake build Yamamura.Research.Split2917AllSymmetricReplay
lake env leanchecker --verbose Yamamura.Research.Split2917AllSymmetricReplay
~~~

~~~lean
import Yamamura.Research.SplitTower2917Discriminant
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

theorem yamamura_degree_81_2917_tower (r : ℕ) (hr : 2≤r) :
    Nonempty ((truncatedLog (81*2917^r)).Gal ≃* Equiv.Perm (Fin (81*2917^r))) := by
  have hpow : 2917 ≤ (2917:ℕ)^r := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<2917) (by omega : 1≤r)
  have hn : 12 ≤ 81*2917^r := by omega
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) (SplitTower2917Discriminant.nonsquare r hr) (alternating_large hn)

#print axioms yamamura_degree_81_2917_tower
~~~
