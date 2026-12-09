# Optional Lean replay of the full symmetric-group conclusion

The standalone PR proves rational discriminant nonsquareness for
every degree $9\cdot37^{2k}$ with $k\ge1$. In a separate checkout
the following checked companion composes it with the project's
local-prime/alternating-group and discriminant-to-Galois bridges.
It proves the symmetric-group conclusion, not just the
discriminant criterion, for every such degree. These four extra
research sources are pinned but not imported by the standalone PR.

| Source file (under Yamamura/Research) | Commit | Git blob |
|---|---|---|
| LongPrimeLocalDegree.lean (#143) | 4e75dae8d30a3fc0026882dd989221b5ca18fc45 | cf9143d2457e6fccc368c911c64f4226a6dcb566 |
| JordanPrimeCycle.lean (#132) | f052c6636c8086126981e89080c6bbb47b9a94ee | ee0e59f5ba9b343f3682be45e200343cefa2e1e2 |
| JordanPrimeInterval.lean (#132) | f052c6636c8086126981e89080c6bbb47b9a94ee | 38d6e7ba21368be4ab7b44faae498e1a5484bfa5 |
| DiscriminantGaloisBridge.lean (#117) | e5a1731966538a1850e8a373952104946b1224af | f14cd97c58f4fe51f23752f08271e06217312967 |

To reproduce, use a disposable checkout, restore the four sources
at the indicated locations, and verify each with git hash-object.
Save the fenced code as Yamamura/Research/P37TowerSymmetricReplay.lean.
With the pinned toolchain:

~~~sh
lake exe cache get
lake build Yamamura.Research.P37TowerSymmetricReplay
lake env leanchecker --verbose Yamamura.Research.P37TowerSymmetricReplay
~~~

The verified theorem uses only propext, Classical.choice and Quot.sound.
Neither this witness family nor the companion proves the all-degree target.

~~~lean
import Yamamura.Research.P37TowerDiscriminant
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

theorem yamamura_degree_9_37_tower (k : ℕ) (hk : 0<k) :
    Nonempty ((truncatedLog (9*37^(2*k))).Gal ≃* Equiv.Perm (Fin (9*37^(2*k)))) := by
  have hpow : 37 ≤ (37:ℕ)^(2*k) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0<37) (by omega : 1≤2*k)
  have hn : 12 ≤ 9*37^(2*k) := by omega
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) (P37TowerDiscriminant.tower_discr_nonsquare k hk) (alternating_large hn)

#print axioms yamamura_degree_9_37_tower
~~~
