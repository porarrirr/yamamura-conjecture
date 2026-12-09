# Shallow ramified transfer without full splitting

The Lean 4.36 modules formalize the shallow transfer in #40/#333
with r≥2. They lift the full-splitting restriction of #343 and formally
allow a singular identity. They do not claim the inverse-Frobenius
Taylor correction or the exceptional depth-two identity shell of
#344 when the unscaled identity harmonic sum has valuation >1.

Let p be an odd prime not dividing m, q=p^r, N=mq with N≡1 mod 4,
and H_m(X)=∑_{j=1}^m X^j/j. Require that v_p(H_m(1))≤1 and
that v_p(H_m(w))<2 at every nonidentity m-th root w in a p-adic
algebraic closure. Then the actual rational discriminant, interpreted
over Q_p, is a nonzero square times

    m * p^(-r(N-2)) * resultant(1+X+⋯+X^(m-1), H_m).

This is a statement about the whole square class in Q_p, not just a
valuation or an extension-field witness. In particular, for m<p one
can replace the nonidentity rootwise condition by the sufficient condition
that the degree-m seed resultant has valuation at most 1. Each harmonic
evaluation is integral in this case, so its norm is at least the norm
of the product. No factoring into unramified orbits is needed.

## Proof mechanism and scope

Separate the coefficients by p-unit and p-divisible indices. At the
first p-unit layer, for z in a ramified orbit, put w=z^p. For a residue
b with p∤b the sum over j of z^(b+pj)/b is zero if w is a nonidentity
m-th root: the geometric sum in w is zero exactly. Replacing 1/b by
1/(b+pj) changes each term by a multiple of p with p-integral
denominator. The leading p eliminates that difference modulo p²;
higher layers and the constant term already carry p². No Teichmüller
lift or assumption m|p−1 appears anywhere in this argument. In the
identity fiber pair the unit indices b and p−b. Their reciprocal
sum is divisible by p, and every wild root of prime order differs
strictly from 1 in the valuation subring. This proves a strict
error smaller than the norm of p, retaining the leading digit
even when the identity value has valuation one. Multiplying the
seed by p^h (e.g., h=floor(log_p m)) allows scaled seed valuations
up to h+1; the theorem states this corollary explicitly.

Lean enumerates the critical roots using a primitive m-th root
times a primitive q-th root. Taking q-th powers permutes the m-th
roots, so the harmonic reference product is H_m(1)^(q−1) times the
q-th power of the rational seed resultant. The strict relative
perturbation inequality descends to Q_p. Hensel at 1 makes the quotient
a square there, and an exact Sylvester identity links it to the
unmodified target's discriminant.

## Reproducible nonsplit control

For (m,p)=(9,11) the exact degree-9 seed resultant is
306236856729921117043081411 / 1626313721561225625600000000,
with residue 10 modulo 11. Also H_9(1)=7129/2520 has residue 1,
and 9 times the resultant has residue 2, a nonsquare. The
order of 11 modulo 9 is 6, so primitive ninth roots do not split
over Q_11. The proved criterion applies to all
degrees 9·11^(2k), k≥1; k=5 gives hard-quarter degree
233436821409=483153², beyond #250's finite root prefix. This does
not assert novelty relative to every paper-only family.

RamifiedSeed9 proves the exact rational resultant by seven verified
Euclidean remainder steps and checks both local residues and the
hard-quarter inequality. The independent script repeats the
arithmetic via Bareiss and rational Euclid. Neither approach expands
the degree-233436821409 polynomial or discriminant.

~~~sh
python3 Yamamura/Research/check_nonsplit_shallow_seed9.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
lake env leanchecker --verbose Yamamura.Research.RamifiedShallowPrecision
lake env leanchecker --verbose Yamamura.Research.RamifiedShallowSquareClass
lake env leanchecker --verbose Yamamura.Research.RamifiedSeed9
~~~

The general problem is unchanged. The formal
`prime_power_even_padic_square` theorem shows that for every odd prime p
and every k≥1 the actual discriminant of F_(p^(2k)) is **square** in Q_p.
In particular, prime-square degrees need an external witness prime;
this is not a global square or a counterexample. For larger scaled
seed norms, formalizing a verified Smith- or Bézout-based certificate
of the necessary rootwise precision remains useful.

## Optional full Galois replay

Restore the four companion files (exact source commits and blobs)
from [the 37-adic replay](p37-tower-symmetric-replay.md) in a disposable
checkout and save the following source as
Yamamura/Research/NonsplitSeed9SymmetricReplay.lean.

~~~sh
lake build Yamamura.Research.NonsplitSeed9SymmetricReplay
lake env leanchecker --verbose Yamamura.Research.NonsplitSeed9SymmetricReplay
~~~

~~~lean
import Yamamura.Research.RamifiedSeed9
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

theorem yamamura_degree_9_11_tower (k : ℕ) (hk : 0<k) :
    Nonempty ((truncatedLog (9*11^(2*k))).Gal ≃* Equiv.Perm (Fin (9*11^(2*k)))) := by
  have hpow : 11 ≤ (11:ℕ)^(2*k) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<11) (by omega : 1≤2*k)
  have hn : 12 ≤ 9*11^(2*k) := by omega
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) (RamifiedSeed9.nine_eleven_nonsquare k hk) (alternating_large hn)

#print axioms yamamura_degree_9_11_tower
~~~
