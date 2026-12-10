import Yamamura.Research.BandTwoAngular

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Yamamura.Research.BandTwoProbeTable

open Polynomial BandTwoAngular ActualAngularSelector TruncatedLogConductorProduct

/-- Row (p,L,D): retain the residue of the odd q-free square root modulo
an even period L divisible by D. Test an Euler inequality without any
field inversion in the finite certificate. -/
structure Row (p L D : ℕ) : Prop where
  period_pos : 0 < L
  period_even : 2 ∣ L
  divisor_period : D ∣ L
  probe_large : 5 ≤ p
  period : (-2 : ZMod p) ^ L = 1
  neg_one_square : IsSquare (-1 : ZMod p)
  good : ∀ x : Fin L, x.val % 2 = 1 → x.val % D = 0 →
    let w : ZMod p := (-2) ^ (x.val * x.val % L) - 1
    w ≠ 0 ∧ w ^ ((p - 1) / 2) ≠ ((-2 : ZMod p) - 1) ^ ((p - 1) / 2)

theorem geom_nonsquare_of_row {p L D t : ℕ} [Fact p.Prime] (h : Row p L D)
    (ht : Odd t) (hD : D ∣ t) : ¬ IsSquare ((geom (ZMod p) (t*t)).eval (-2)) := by
  let x : Fin L := ⟨t % L, Nat.mod_lt _ h.period_pos⟩
  have h2 : x.val % 2 = 1 := by
    change t % L % 2 = 1
    rw [Nat.mod_mod_of_dvd _ h.period_even]
    exact Nat.odd_iff.mp ht
  have hDx : x.val % D = 0 := by
    change t % L % D = 0
    rw [Nat.mod_mod_of_dvd _ h.divisor_period]
    exact Nat.mod_eq_zero_of_dvd hD
  obtain ⟨hnz, hEuler⟩ := h.good x h2 hDx
  have hx : (-2 : ZMod p) ^ (t*t) = (-2 : ZMod p) ^ (x.val*x.val % L) := calc
    _ = (-2 : ZMod p) ^ ((t*t) % L + L * ((t*t) / L)) :=
      congrArg (fun k : ℕ ↦ (-2 : ZMod p)^k) (Nat.mod_add_div (t*t) L).symm
    _ = _ := by
      rw [pow_add, pow_mul, h.period, one_pow, mul_one, Nat.mul_mod]
  have hden : (-2 - 1 : ZMod p) ≠ 0 := by
    have hp3 : (3 : ZMod p) ≠ 0 := by
      rw [show (3 : ZMod p) = ((3 : ℕ) : ZMod p) from rfl, ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun H ↦ (by have := h.probe_large; omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) H)
    simpa only [show (-2 - 1 : ZMod p) = - (3 : ZMod p) by ring, neg_ne_zero] using hp3
  have h1 : (-2 : ZMod p) ≠ 1 :=
    fun he ↦ hden (sub_eq_zero.mpr he)
  rintro ⟨z,hz⟩
  rw [geom, eval_geom_sum, geom_sum_eq h1, hx] at hz
  have hr := (div_eq_iff hden).mp hz
  have hz0 : z ≠ 0 := by
    intro H
    apply hnz
    rw [hr, H, zero_mul, zero_mul]
  have hp : p.Prime := Fact.out
  have hpOdd : Odd p := hp.odd_of_ne_two (by have := h.probe_large; omega)
  have hpow : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨k,hk⟩ := hpOdd
    omega
  apply hEuler
  rw [hr, mul_pow, ← pow_two, ← pow_mul, hpow, ZMod.pow_card_sub_one_eq_one hz0, one_mul]

/-- A finite row certifies a detector at any actual band-two degree whose
odd square root retains the divisor D after p-primary stripping. -/
theorem actual_witness_of_row {p L D e s : ℕ} [Fact p.Prime] (h : Row p L D)
    (hs : Odd s) (hDs : D ∣ s) (hpD : ¬p ∣ D) (he : 1 ≤ e)
    (hlo : 2 * p ^ e ≤ s*s) (hhi : s*s < 3 * p ^ e) :
    ∃ r : ℕ, r.Prime ∧ r ≠ p ∧ Odd ((conductorProduct (s*s)).natAbs.factorization r) ∧
      ¬ IsSquare (Yamamura.truncatedLog (s*s)).discr := by
  let n := s*s
  let t := ordCompl[p] s
  let N := t*t
  have hp : p.Prime := Fact.out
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
  have htD : D ∣ t := Nat.dvd_ordCompl_of_dvd_not_dvd hDs hpD
  have hEven : Even (N - 1) := by
    obtain ⟨k,hk⟩ := htOdd.mul htOdd
    change N = 2*k + 1 at hk
    exact ⟨k, by omega⟩
  have hn : 2 ≤ n := by
    have he' : 0 < p ^ e := pow_pos hp.pos _
    change 2 * p ^ e ≤ n at hlo
    omega
  obtain ⟨c,hc,hr⟩ := signedProjection_band_two hp (by have := h.probe_large; omega)
    he hlo hhi hN hEven hNt
  have H : ¬ IsSquare (signedProjection n p : ZMod p) := by
    rw [hr]
    intro hh
    have hcs : IsSquare (c ^ (N - 1)) := by
      obtain ⟨k,hk⟩ := hEven
      exact ⟨c ^ k, by rw [hk, pow_add]⟩
    apply geom_nonsquare_of_row h htOdd htD
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ hc)] using hh.div hcs
  obtain ⟨r,hr',hrp,ho,_,hd⟩ :=
    discriminant_not_square_of_actual_projected_residue (b := 1) hn rfl hs hp
      (by rw [pow_one]; exact actual_projected_nonsquare_of_signed hp h.neg_one_square H)
  exact ⟨r,hr',hrp,ho,hd⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem row_41 : Row 41 20 5 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨9, by decide⟩, ?_⟩
  decide

theorem row_89 : Row 89 22 11 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨34, by decide⟩, ?_⟩
  decide

theorem row_113 : Row 113 28 7 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨15, by decide⟩, ?_⟩
  decide

theorem row_137 : Row 137 68 17 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨37, by decide⟩, ?_⟩
  decide

theorem row_157 : Row 157 52 13 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨28, by decide⟩, ?_⟩
  decide

theorem row_229 : Row 229 76 19 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨107, by decide⟩, ?_⟩
  decide

theorem row_277 : Row 277 92 23 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨60, by decide⟩, ?_⟩
  decide

theorem row_233 : Row 233 58 29 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨89, by decide⟩, ?_⟩
  decide

private local instance : Fact (Nat.Prime 41) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

theorem ramified_five_divisible_anchor :
    let n := 2665*2665
    6 * 2 ^ 22 < 4 * n ∧ 4 * n < 7 * 2 ^ 22 ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_,_,_,_,h⟩ := actual_witness_of_row (s := 2665) (e := 4)
    row_41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, h⟩

theorem ramified_seven_divisible_anchor :
    let n := 21357*21357
    6 * 2 ^ 28 < 4 * n ∧ 4 * n < 7 * 2 ^ 28 ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_,_,_,_,h⟩ := actual_witness_of_row (s := 21357) (e := 4)
    row_113 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨by decide, by decide, h⟩

end Yamamura.Research.BandTwoProbeTable

