# Two long primes force logarithmic irreducibility

Scope: formalization for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1). Discharges the local-degree hypothesis of [#132](https://github.com/porarrirr/yamamura-conjecture/pull/132), and checks an irreducibility argument using two distinct primes. No general Newton polygon implementation or discriminant arithmetic is assumed.

Let p be prime and n/2 < p < n. In Q_p, F_n has unit leading and constant coefficient, and exactly one coefficient of norm greater than 1: the coefficient of X^p, of norm p. If all its roots in the algebraic closure had norm at least 1, the product relation would force all to have norm 1. Multiplying their monic linear factors would then bound every coefficient's norm by 1, a contradiction. At a small root x, all terms except the terms of indices 0 and p have norm less than 1. Ultrametric cancellation implies that the exceptional terms have equal norms, hence the p-th power of the norm of x is 1/p. Because all conjugates over Q_p have the same norm and the constant term of the minimal polynomial has integral valuation, p divides its degree. The degree lies between 1 and n < 2p, so it is exactly p. Lean also transports this root into the chosen splitting field of the base change.

The same argument for the reciprocal polynomial shows that the original polynomial has a root of norm greater than 1 whose minimal-polynomial degree is divisible by n−p. Its factor is distinct from the degree-p factor, since conjugates have the same norm. The two distinct irreducible factors together have degree at least n, so have degrees exactly p and n−p and exhaust F_n up to its leading scalar. This does not assume global irreducibility.

A nontrivial factorization of F_n over Q would therefore have factor degrees p and n−p for every such prime p. Two distinct primes p and q strictly greater than n/2 give incompatible unordered pairs. The generic bridge is `truncation_irreducible_of_two_long_primes`. The companion [#132](https://github.com/porarrirr/yamamura-conjecture/pull/132) verifies existence of two such primes for every n ≥ 12, as well as the Jordan and base-change arguments. Those modules were checked together with this module and the pinned [#117](https://github.com/porarrirr/yamamura-conjecture/pull/117) discriminant consumer locally. They are not imports of this standalone PR.

Open: finish pipeline integration after review, verify the remaining small degrees, and prove the rational discriminant nonsquare for every unresolved degree. No new discriminant witness is claimed here.

Replay with Lean/Mathlib 4.36.0: `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`.

## Replaying the three-module connection

After placing the verified endpoint files from #117 and #132 into the checkout, run `lake build`, then check the following as a Lean file outside the repository. This connection leaves only the discriminant hypothesis for every degree at least twelve.

```lean
import Yamamura.Research.LongPrimeLocalDegree
import Yamamura.Research.JordanPrimeCycle
import Yamamura.Research.DiscriminantGaloisBridge

open Polynomial Yamamura Yamamura.Research

theorem truncation_irreducible_large {n : ℕ} (hn : 12 ≤ n) : Irreducible (truncatedLog n) := by
  obtain ⟨p, q, hp, hq, hpq, hp1, hp2, hq1, hq2⟩ := JordanPrimeInterval.exists_two_primes_mid n hn
  exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes n p q hp hq hpq hp1 hp2 hq1 hq2

theorem truncation_alternating_large {n : ℕ} (hn : 12 ≤ n) :
    DiscriminantGaloisBridge.alternatingRoots (truncatedLog n) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog n)).range := by
  classical
  have hn0 : 0 < n := by omega
  have hd := LongPrimeLocalDegree.truncation_natDegree hn0
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) (truncation_irreducible_large hn) (hd.symm ▸ (by omega : 8 ≤ n)) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  have hb' : n < 2 * p := hd ▸ hb
  have hf' : p + 3 ≤ n := hd ▸ hf
  obtain ⟨x, _, hdegree⟩ := LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb'
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree (truncatedLog n)
    (truncation_irreducible_large hn) x hdegree

theorem yamamura_large_of_nonsquare {n : ℕ} (hn : 12 ≤ n)
    (hD : ¬ IsSquare (truncatedLog n).discr) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) :=
  DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) hD (truncation_alternating_large hn)

#print axioms yamamura_large_of_nonsquare
#print axioms truncation_alternating_large
```
