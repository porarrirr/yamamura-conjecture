import Yamamura.Research.BandTwoAngular

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Yamamura.Research.BandTwoMovingProbes

open Polynomial
open BandTwoAngular ActualAngularSelector TruncatedLogConductorProduct

private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 97) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 109) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 241) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 433) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 1009) := ⟨by decide⟩

def Probe (p : ℕ) : Prop :=
  p = 13 ∨ p = 37 ∨ p = 97 ∨ p = 109 ∨ p = 241 ∨ p = 433 ∨ p = 1009

private theorem square_mod_36 {t : ℕ} (ht : Odd t) (h3 : 3 ∣ t) :
    (t * t) % 36 = 9 := by
  obtain ⟨k,hk⟩ := h3
  rw [hk, Nat.odd_mul] at ht
  obtain ⟨j,hj⟩ := ht.2
  rw [hk, hj, show (3 * (2 * j + 1)) * (3 * (2 * j + 1)) =
      (j*j+j)*36 + 9 by ring]
  simp

private theorem square_mod_48 {t : ℕ} (ht : Odd t) (h3 : 3 ∣ t) :
    (t * t) % 48 = 9 ∨ (t * t) % 48 = 33 := by
  have h2 : t % 48 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 48)]
    exact Nat.odd_iff.mp ht
  have h3' : t % 48 % 3 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 48)]
    exact Nat.mod_eq_zero_of_dvd h3
  have hl : t % 48 < 48 := Nat.mod_lt _ (by decide)
  have H : t % 48 = 3 ∨ t % 48 = 9 ∨ t % 48 = 15 ∨ t % 48 = 21 ∨
      t % 48 = 27 ∨ t % 48 = 33 ∨ t % 48 = 39 ∨ t % 48 = 45 := by omega
  rw [Nat.mul_mod]
  rcases H with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem square_mod_72 {t : ℕ} (ht : Odd t) (h3 : 3 ∣ t) :
    (t * t) % 72 = 9 := by
  obtain ⟨k,hk⟩ := h3
  rw [hk, Nat.odd_mul] at ht
  obtain ⟨j,hj⟩ := ht.2
  obtain ⟨v,hv⟩ := Nat.even_mul_succ_self j
  have H : (3 * (2*j+1)) * (3 * (2*j+1)) = v * 72 + 9 := by
    calc
      _ = 36 * (j*(j+1)) + 9 := by ring
      _ = _ := by rw [hv]; ring
  rw [hk,hj,H]
  simp

private theorem square_mod_504 {t : ℕ} (ht : Odd t) (h3 : 3 ∣ t) :
    (t*t) % 504 = 9 ∨ (t*t) % 504 = 81 ∨
      (t*t) % 504 = 225 ∨ (t*t) % 504 = 441 := by
  obtain ⟨k,hk⟩ := h3
  rw [hk, Nat.odd_mul] at ht
  have h2 : k % 56 % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 56)]
    exact Nat.odd_iff.mp ht.2
  have H : (k*k) % 56 = 1 ∨ (k*k) % 56 = 9 ∨
      (k*k) % 56 = 25 ∨ (k*k) % 56 = 49 := by
    rw [Nat.mul_mod]
    have hb := Nat.mod_lt k (by decide : 0 < 56)
    generalize k % 56 = a at hb h2 ⊢
    interval_cases a <;> norm_num at h2 <;> norm_num
  rw [hk, show (3*k)*(3*k) = 9*(k*k) by ring, show 504 = 9*56 by decide,
    Nat.mul_mod_mul_left]
  rcases H with h | h | h | h <;> rw [h] <;> decide

private theorem geom_eval_period {p N T j : ℕ} [Fact p.Prime]
    (hT : (-2 : ZMod p) ^ T = 1) (hj : N % T = j)
    (h1 : (-2 : ZMod p) ≠ 1) :
    (geom (ZMod p) N).eval (-2) =
      (((-2 : ZMod p) ^ j - 1) / (-2 - 1)) := by
  have hx : (-2 : ZMod p) ^ N = (-2 : ZMod p) ^ j := calc
    _ = (-2 : ZMod p) ^ (N % T + T * (N / T)) :=
      congrArg (fun k : ℕ ↦ (-2 : ZMod p) ^ k) (Nat.mod_add_div N T).symm
    _ = _ := by rw [pow_add, pow_mul, hT, one_pow, mul_one, hj]
  rw [geom, eval_geom_sum, geom_sum_eq h1, hx]

set_option maxHeartbeats 1000000 in
theorem geom_nonsquare_of_three_dvd {p t : ℕ} (hp : Probe p) (ht : Odd t) (h3 : 3 ∣ t) :
    ¬ IsSquare ((geom (ZMod p) (t*t)).eval (-2)) := by
  have h36 := square_mod_36 ht h3
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [geom_eval_period (T := 36) (by decide) h36 (by decide)]
    have H : (((-2 : ZMod 13) ^ 9 - 1) / (-2 - 1)) = 2 :=
      (div_eq_iff (by decide : (-2 - 1 : ZMod 13) ≠ 0)).mpr (by decide)
    rw [H]
    decide
  · rw [geom_eval_period (T := 36) (by decide) h36 (by decide)]
    have H : (((-2 : ZMod 37) ^ 9 - 1) / (-2 - 1)) = 23 :=
      (div_eq_iff (by decide : (-2 - 1 : ZMod 37) ≠ 0)).mpr (by decide)
    rw [H]
    decide
  · rcases square_mod_48 ht h3 with h9 | h33
    · rw [geom_eval_period (T := 48) (by decide) h9 (by decide)]
      have H : (((-2 : ZMod 97) ^ 9 - 1) / (-2 - 1)) = 74 :=
        (div_eq_iff (by decide : (-2 - 1 : ZMod 97) ≠ 0)).mpr (by decide)
      rw [H]
      decide
    · rw [geom_eval_period (T := 48) (by decide) h33 (by decide)]
      have H : (((-2 : ZMod 97) ^ 33 - 1) / (-2 - 1)) = 56 :=
        (div_eq_iff (by decide : (-2 - 1 : ZMod 97) ≠ 0)).mpr (by decide)
      rw [H]
      decide
  · rw [geom_eval_period (T := 36) (by decide) h36 (by decide)]
    have H : (((-2 : ZMod 109) ^ 9 - 1) / (-2 - 1)) = 62 :=
      (div_eq_iff (by decide : (-2 - 1 : ZMod 109) ≠ 0)).mpr (by decide)
    rw [H]
    decide


  · have h24 : (t*t)%24=9 := by
      have h := Nat.mod_mod_of_dvd (t*t) (by decide : 24 ∣ 72)
      rw [square_mod_72 ht h3] at h
      exact h.symm
    rw [geom_eval_period (T := 24) (by decide) h24 (by decide)]
    have H : (((-2 : ZMod 241) ^ 9 - 1) / (-2 - 1)) = 171 :=
      (div_eq_iff (by decide : (-2 - 1 : ZMod 241) ≠ 0)).mpr (by decide)
    rw [H]
    decide
  · rw [geom_eval_period (T := 72) (by decide) (square_mod_72 ht h3) (by decide)]
    have H : (((-2 : ZMod 433) ^ 9 - 1) / (-2 - 1)) = 171 :=
      (div_eq_iff (by decide : (-2 - 1 : ZMod 433) ≠ 0)).mpr (by decide)
    rw [H]
    decide
  · rcases square_mod_504 ht h3 with h9 | h81 | h225 | h441
    · rw [geom_eval_period (T := 504) (by decide) h9 (by decide)]
      have H : (((-2 : ZMod 1009) ^ 9 - 1) / (-2 - 1)) = 171 :=
        (div_eq_iff (by decide : (-2 - 1 : ZMod 1009) ≠ 0)).mpr (by decide)
      rw [H]
      decide
    · rw [geom_eval_period (T := 504) (by decide) h81 (by decide)]
      have H : (((-2 : ZMod 1009) ^ 81 - 1) / (-2 - 1)) = 237 :=
        (div_eq_iff (by decide : (-2 - 1 : ZMod 1009) ≠ 0)).mpr (by decide)
      rw [H]
      decide
    · rw [geom_eval_period (T := 504) (by decide) h225 (by decide)]
      have H : (((-2 : ZMod 1009) ^ 225 - 1) / (-2 - 1)) = 298 :=
        (div_eq_iff (by decide : (-2 - 1 : ZMod 1009) ≠ 0)).mpr (by decide)
      rw [H]
      decide
    · rw [geom_eval_period (T := 504) (by decide) h441 (by decide)]
      have H : (((-2 : ZMod 1009) ^ 441 - 1) / (-2 - 1)) = 419 :=
        (div_eq_iff (by decide : (-2 - 1 : ZMod 1009) ≠ 0)).mpr (by decide)
      rw [H]
      decide

theorem probe_neg_one_isSquare {p : ℕ} (hp : Probe p) : IsSquare (-1 : ZMod p) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨22, by decide⟩
  · exact ⟨33, by decide⟩
  · exact ⟨64, by decide⟩
  · exact ⟨179, by decide⟩
  · exact ⟨469, by decide⟩

/-- If the square root is divisible by 3, any of the seven exhibited
second-band probes forces a different rational prime of odd valuation. The
probe is allowed to divide the original degree. -/
theorem actual_witness_of_one_band {p e s : ℕ} [Fact p.Prime] (hp' : Probe p)
    (hs : Odd s) (h3 : 3 ∣ s) (he : 1 ≤ e) (hlo : 2 * p ^ e ≤ s*s)
    (hhi : s*s < 3 * p ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  let n := s*s
  let t := ordCompl[p] s
  let N := t*t
  have hp : p.Prime := Fact.out
  have hple : 13 ≤ p := by
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hminus : IsSquare (-1 : ZMod p) := probe_neg_one_isSquare hp'
  have hs0 : s ≠ 0 := by
    obtain ⟨k,hk⟩ := hs
    omega
  have ht0 : 0 < t := Nat.ordCompl_pos p hs0
  have hN : 0 < N := Nat.mul_pos ht0 ht0
  have hNt : ordCompl[p] n = N := Nat.ordCompl_mul _ _ _
  have htOdd : Odd t := by
    obtain ⟨k, hk⟩ := show t ∣ s from Nat.ordCompl_dvd s p
    rw [hk, Nat.odd_mul] at hs
    exact hs.1
  have ht3 : 3 ∣ t := Nat.dvd_ordCompl_of_dvd_not_dvd h3
    (fun h ↦ (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) h))
  have hEven : Even (N - 1) := by
    obtain ⟨k,hk⟩ := htOdd.mul htOdd
    change N = 2*k + 1 at hk
    exact ⟨k, by omega⟩
  have hn : 2 ≤ n := by
    have he' : 0 < p ^ e := pow_pos hp.pos _
    change 2 * p ^ e ≤ n at hlo
    omega
  obtain ⟨c,hc,hr⟩ := signedProjection_band_two hp (by omega) he hlo hhi hN hEven hNt
  have H : ¬ IsSquare (signedProjection n p : ZMod p) := by
    rw [hr]
    intro h
    have hcs : IsSquare (c ^ (N - 1)) := by
      obtain ⟨k,hk⟩ := hEven
      exact ⟨c ^ k, by rw [hk, pow_add]⟩
    apply geom_nonsquare_of_three_dvd hp' htOdd ht3
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ hc)] using h.div hcs
  obtain ⟨r,hr',hrp,ho,_,hd⟩ :=
    discriminant_not_square_of_actual_projected_residue (b := 1) hn rfl hs hp
      (by rw [pow_one]; exact actual_projected_nonsquare_of_signed hp hminus H)
  exact ⟨r,hr',hrp,ho,hd⟩

/-- A strict-Q3 anchor with three prime divisors in its degree. -/
theorem ramified_three_prime_anchor :
    let n := 3549 * 3549
    6 * 2 ^ 23 < 4 * n ∧ 4 * n < 7 * 2 ^ 23 ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_,_,_,_,h⟩ := actual_witness_of_one_band (p:=13) (e:=6) (s:=3549)
    (Or.inl rfl) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, h⟩

end Yamamura.Research.BandTwoMovingProbes

