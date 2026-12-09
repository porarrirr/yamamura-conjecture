module

public import Yamamura.Research.AdaptiveBandTwoHardPrefix
public import Yamamura.Research.DiscriminantGaloisBridge
import all Yamamura.Research.DiscriminantGaloisBridge
public import Yamamura.Research.LongPrimeLocalDegree
public import Yamamura.Research.JordanPrimeInterval
public import Yamamura.Research.JordanPrimeCycle
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.AdaptiveBandTwoCore

open Polynomial

private theorem irreducible_large {n : ℕ} (hn : 12≤n) :
    Irreducible (truncatedLog n) := by
  obtain ⟨p,q,hp,hq,hpq,hp1,hp2,hq1,hq2⟩ := JordanPrimeInterval.exists_two_primes_mid n hn
  exact LongPrimeLocalDegree.truncation_irreducible_of_two_long_primes
    n p q hp hq hpq hp1 hp2 hq1 hq2

private theorem alternating_large {n : ℕ} (hn : 12≤n) :
    DiscriminantGaloisBridge.alternatingRoots (truncatedLog n) ≤
      (DiscriminantGaloisBridge.rootAction (truncatedLog n)).range := by
  classical
  have hn0 : 0<n := by omega
  have hd := LongPrimeLocalDegree.truncation_natDegree hn0
  refine JordanPrimeCycle.gal_alternating_le_of_irreducible_of_long_prime_window
    (truncatedLog n) (irreducible_large hn) (hd.symm ▸ (by omega : 8≤n)) ?_
  intro p hp hb hf
  let : Fact p.Prime := ⟨hp⟩
  have hb' : n<2*p := hd ▸ hb
  have hf' : p+3≤n := hd ▸ hf
  obtain ⟨x,_,hdegree⟩ :=
    LongPrimeLocalDegree.exists_long_band_local_degree p n (by omega) hb'
  exact JordanPrimeCycle.dvd_gal_card_of_dvd_local_minpoly_natDegree
    (truncatedLog n) (irreducible_large hn) x hdegree

/-- Complete symmetric-group result in the certified hard-quarter prefix.
This is a bounded degree theorem, not an unrestricted Yamamura result. -/
theorem galois_hard_10001_61304 (s k : ℕ) (hs0 : 10000<s) (hs1 : s<61305)
    (hs : s%2=1) (hlo : 6*2^k≤4*s^2) (hhi : 4*s^2<7*2^k) :
    Nonempty ((truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  have h12 : 12≤s^2 := (by decide : 12≤(10001:ℕ)^2).trans (Nat.pow_le_pow_left hs0 2)
  exact DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) (nonsquare_hard_10001_61304 s k hs0 hs1 hs hlo hhi) (alternating_large h12)

end Yamamura.Research.AdaptiveBandTwoCore
