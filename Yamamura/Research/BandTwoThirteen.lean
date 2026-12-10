import Yamamura.Research.BandTwoAngular

set_option autoImplicit false

namespace Yamamura.Research.BandTwoThirteen

open Polynomial
open BandTwoAngular ActualAngularSelector TruncatedLogConductorProduct

private local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem even_three_power_mod_twelve (b : ℕ) :
    3 ^ (2 * (b + 1)) % 12 = 9 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 2 * (b + 1 + 1) = 2 * (b + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
    decide

private theorem geom_value (b : ℕ) :
    (geom (ZMod 13) (3 ^ (2 * (b + 1)))).eval (-2) = 2 := by
  let N : ℕ := 3 ^ (2 * (b + 1))
  have hN : N % 12 = 9 := even_three_power_mod_twelve b
  have hperiod : (-2 : ZMod 13) ^ 12 = 1 := by decide
  have hx : (-2 : ZMod 13) ^ N = (-2 : ZMod 13) ^ 9 := calc
    _ = (-2 : ZMod 13) ^ (N % 12 + 12 * (N / 12)) :=
      congrArg (fun e : ℕ ↦ (-2 : ZMod 13) ^ e) (Nat.mod_add_div N 12).symm
    _ = _ := by rw [pow_add, pow_mul, hperiod, one_pow, mul_one, hN]
  change (geom (ZMod 13) N).eval (-2) = 2
  rw [geom, eval_geom_sum, geom_sum_eq (by decide : (-2 : ZMod 13) ≠ 1), hx]
  exact (div_eq_iff (by decide : (-2 - 1 : ZMod 13) ≠ 0)).mpr (by decide)

/-- Any degree with only 13 and 3 in its square root, with a nontrivial
3-primary part and in the second 13-band, forces an odd-valuation rational
prime different from 13. -/
theorem actual_witness {a b e : ℕ} (hb : 0 < b) (he : 1 ≤ e)
    (hlo : 2 * 13 ^ e ≤ 13 ^ (2 * a) * 3 ^ (2 * b))
    (hhi : 13 ^ (2 * a) * 3 ^ (2 * b) < 3 * 13 ^ e) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 13 ∧
      Odd ((conductorProduct (13 ^ (2 * a) * 3 ^ (2 * b))).natAbs.factorization p) ∧
      ¬ IsSquare (Yamamura.truncatedLog (13 ^ (2 * a) * 3 ^ (2 * b))).discr := by
  let n := 13 ^ (2 * a) * 3 ^ (2 * b)
  let N := 3 ^ (2 * b)
  let s := 13 ^ a * 3 ^ b
  have hp : Nat.Prime 13 := by decide
  have hN : 0 < N := pow_pos (by decide : 0 < (3 : ℕ)) _
  have hEven : Even (N - 1) := by
    obtain ⟨j,hj⟩ := (show Odd N from (show Odd (3 : ℕ) by decide).pow)
    exact ⟨j, by omega⟩
  have hn0 : 2 ≤ n := by
    have hh : 0 < (13 : ℕ) ^ e := pow_pos (by decide) _
    change 2 * 13 ^ e ≤ n at hlo
    omega
  have hns : n = s * s := by
    dsimp only [n, s]
    rw [Nat.mul_comm 2 a, Nat.mul_comm 2 b, pow_mul, pow_mul, pow_two, pow_two]
    ring
  have hs : Odd s := ((show Odd (13 : ℕ) by decide).pow).mul
    ((show Odd (3 : ℕ) by decide).pow)
  have hnot : ¬13 ∣ N := by
    intro h
    exact (by decide : (13 : ℕ) ≠ 3)
      ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h))
  have hcompl : ordCompl[13] n = N := Nat.ordCompl_pow_mul_of_not_dvd _ hp hnot
  obtain ⟨c, hc, hr⟩ := signedProjection_band_two hp (by decide) he hlo hhi hN hEven hcompl
  have hval : (geom (ZMod 13) N).eval (-2) = 2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    exact geom_value k
  have H : ¬ IsSquare (signedProjection n 13 : ZMod 13) := by
    rw [hr, hval]
    intro hw
    have hcs : IsSquare (c ^ (N - 1)) := by
      obtain ⟨k,hk⟩ := hEven
      exact ⟨c ^ k, by rw [hk, pow_add]⟩
    apply (by decide : ¬ IsSquare (2 : ZMod 13))
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero _ hc)] using hw.div hcs
  obtain ⟨p,hpp,hpq,ho,_,hdisc⟩ :=
    discriminant_not_square_of_actual_projected_residue (b := 1) hn0 hns hs hp
      (by rw [pow_one]; exact actual_projected_nonsquare_of_signed hp ⟨5, by decide⟩ H)
  exact ⟨p,hpp,hpq,ho,hdisc⟩

/-- Every degree 3^8 · 13^(2a) lies in the same second 13-band. -/
theorem fixed_three_eighth (a : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 13 ∧
      Odd ((conductorProduct (13 ^ (2 * a) * 3 ^ 8)).natAbs.factorization p) ∧
      ¬ IsSquare (Yamamura.truncatedLog (13 ^ (2 * a) * 3 ^ 8)).discr := by
  apply actual_witness (b := 4) (e := 2 * a + 3) (by decide) (by omega)
  · rw [pow_add]
    calc
      2 * (13 ^ (2 * a) * 13 ^ 3) = 13 ^ (2 * a) * (2 * 13 ^ 3) := by ring
      _ ≤ 13 ^ (2 * a) * 3 ^ (2 * 4) := Nat.mul_le_mul_left _ (by decide)
  · rw [pow_add]
    calc
      _ < 13 ^ (2 * a) * (3 * 13 ^ 3) := Nat.mul_lt_mul_of_pos_left (by decide) (pow_pos (by decide) _)
      _ = 3 * (13 ^ (2 * a) * 13 ^ 3) := by ring

/-- A strict third-quarter degree at which the prime 13 divides the degree. -/
theorem ramified_strict_third_quartile_anchor :
    let n := 13 ^ (2 * 5) * 3 ^ 8
    6 * 2 ^ 49 < 4 * n ∧ 4 * n < 7 * 2 ^ 49 ∧
      ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  obtain ⟨_, _, _, _, h⟩ := fixed_three_eighth 5
  exact ⟨by decide, by decide, h⟩

end Yamamura.Research.BandTwoThirteen

