module

public import Yamamura.Research.ElevenHenselOrbitExamples
public import Yamamura.Research.DiscriminantGaloisBridge
import all Yamamura.Research.DiscriminantGaloisBridge
public import Yamamura.Research.LongPrimeLocalDegree
public import Yamamura.Research.JordanPrimeInterval
public import Yamamura.Research.JordanPrimeCycle
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.ElevenHenselOrbitGalois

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


/-- The symmetric group conclusion once either active orbit has
given a nonsquare discriminant. -/
theorem galois_of_nonsquare {n : ℕ} (hn : 12≤n)
    (hD : ¬ IsSquare (truncatedLog n).discr) :
    Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n)) :=
  DiscriminantGaloisBridge.yamamura_of_alternating_and_nonsquare
    (by omega) hD (alternating_large hn)

open ElevenHenselOrbitEnd

theorem sixth_active_symmetric (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hs11 : s%11≠0) (hlo : 6*11^e≤s^2) (hhi : s^2<7*11^e) (ht : 16105∣s) :
    Nonempty ((truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  have hpow : 11≤11^e := by simpa using (Nat.pow_le_pow_right (by decide : 0<11) he)
  exact galois_of_nonsquare (by omega) (sixth_active_of_16105_dvd s e he hs hs11 hlo hhi ht)

theorem eighth_active_symmetric (s e : ℕ) (he : 1≤e) (hs : s%2=1)
    (hs11 : s%11≠0) (hlo : 8*11^e≤s^2) (hhi : s^2<9*11^e) (ht : 9743585∣s) :
    Nonempty ((truncatedLog (s^2)).Gal ≃* Equiv.Perm (Fin (s^2))) := by
  have hpow : 11≤11^e := by simpa using (Nat.pow_le_pow_right (by decide : 0<11) he)
  exact galois_of_nonsquare (by omega) (eighth_active_of_9743585_dvd s e he hs hs11 hlo hhi ht)

theorem hard_six_symmetric :
    Nonempty ((truncatedLog (1336715^2)).Gal ≃* Equiv.Perm (Fin (1336715^2))) :=
  galois_of_nonsquare (by decide) hard_six_example.2.2

theorem hard_eight_symmetric :
    Nonempty ((truncatedLog (22127681535^2)).Gal ≃* Equiv.Perm (Fin (22127681535^2))) :=
  galois_of_nonsquare (by decide) hard_eight_example.2.2

end Yamamura.Research.ElevenHenselOrbitGalois
