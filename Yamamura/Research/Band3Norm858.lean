module

public import Yamamura.Research.Band3Inert
import all Yamamura.Research.Band3Inert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The complementary sign of an actual third-band norm candidate -/

public section
namespace Yamamura.Research.OddSquare

/-- At a zero the norm candidate differs from 858 by a nonzero
square. The proof takes the *other* normalization, s = -2u,
so the same chord identity now gives a nonvanishing square. -/
theorem third_zero_858 {F : Type*} [Field F] {j : ℕ} {u : F}
    (hu : u^2 = 3) (hun : u^(2*j+1) = 1) (h2 : (2:F) ≠ 0)
    (hz : (thirdValue (2*j+1) : F) = 0) :
    ∃ y : F, y ≠ 0 ∧ 11*(4*u+3) = 858*y^2 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hun
    exact zero_ne_one hun
  let t := 3/(2*u)
  have ht : (2*u)*t = 3 := mul_div_cancel₀ _ (mul_ne_zero h2 hu0)
  have h12 : (-(2*u))^2 = 12 := by rw [neg_sq, mul_pow, hu]; ring
  have h3 : (-(2*u))*t = -3 := by rw [neg_mul, ht]
  have h6 : (6:F)^(2*j+1) = 2^(2*j+1) := by
    rw [show (6:F) = 2*3 by ring, mul_pow, ← hu, ← pow_mul, Nat.mul_comm 2 (2*j+1),
      pow_mul, hun, one_pow, mul_one]
  have hpow : (-(2*u))^(2*j+1) = -(2^(2*j+1)) := by
    rw [(show Odd (2*j+1) from ⟨j,rfl⟩).neg_pow, mul_pow, hun, mul_one]
  have hh := eleven_mul_resultant_geomPoly_quad3_int (show 1 ≤ 2*j+1 by omega)
  change 11 * thirdValue (2*j+1) = _ at hh
  have hc : 11 * (thirdValue (2*j+1) : F) =
      6^(2*j+1)+2^(2*j+1)-(lucas3 (2*j+1):F) := by
    simpa using congrArg (Int.castRingHom F) hh
  rw [hz, mul_zero, h6, scale_trace h12 h3, hpow, (trace_chord t j).1] at hc
  have hch : (2-t)*chord t j ^ 2 = 4 := by
    apply mul_left_cancel₀ (pow_ne_zero (2*j+1) h2)
    linear_combination hc
  have h4 : (4:F) ≠ 0 := by
    rw [show (4:F)=2*2 by ring]
    exact mul_ne_zero h2 h2
  have hch0 : chord t j ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide),mul_zero] at hch
    exact h4 hch.symm
  have hm : 11*(4*u+3)*(2-t)*(4*u) = 858 := by
    linear_combination 352*hu - 22*(4*u+3)*ht
  have hv : (u^(j+1))^2 = u := by
    rw [← pow_mul, show (j+1)*2 = 2*j+1+1 by omega, pow_succ, hun, one_mul]
  refine ⟨chord t j / (4*u^(j+1)),
    div_ne_zero hch0 (mul_ne_zero h4 (pow_ne_zero _ hu0)), ?_⟩
  rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _
    (mul_ne_zero h4 (pow_ne_zero _ hu0))), mul_pow, hv]
  linear_combination (chord t j)^2 * hm - (11*(4*u+3)*(4*u))*hch

/-- No split condition: for every zero of the actual auxiliary,
the two rational signs agree, including their possible vanishing. -/
theorem third_zero_858_iff {p n : ℕ} (hp : p.Prime) (h13 : 13 < p) (hn : Odd n)
    (h3 : (3:ZMod p)^n = 1) (hz : (p:ℤ) ∣ thirdValue n) :
    IsSquare (11*(4*(3:ZMod p)^(n/2+1)+3)) ↔ IsSquare (858:ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,rfl⟩ := hn
  rw [show (2*j+1)/2 = j by omega]
  let u := (3:ZMod p)^(j+1)
  have hu : u^2 = 3 := by
    unfold u
    rw [← pow_mul, show (j+1)*2=2*j+1+1 by omega, pow_succ, h3, one_mul]
  have hun : u^(2*j+1) = 1 := by
    unfold u
    rw [← pow_mul, Nat.mul_comm, pow_mul, h3, one_pow]
  have h2 : (2:ZMod p) ≠ 0 := digit_ne_zero (by omega) 2 (by decide) (by decide)
  obtain ⟨y,hy,he⟩ := third_zero_858 hu hun h2
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz)
  change IsSquare (11*(4*u+3)) ↔ _
  rw [he]
  refine ⟨fun h => ?_, fun h => h.mul (IsSquare.sq _)⟩
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero _ hy)] using h.div (IsSquare.sq y)

/-- A pure congruence gate for every third-band height. Unlike the
inert order bound it needs neither inertness nor a gcd condition. -/
theorem third_norm_858 {m p e : ℕ} (hp : p.Prime) (h13 : 13 < p)
    (ho : m % 2 = 1) (he : 0 < e) (hl : 3*p^e ≤ m^2) (hu : m^2 < 4*p^e)
    (h : ThirdNormCandidate (m^2) p) (hs : IsSquare (858:ZMod p)) :
    ThirdDetects m p := by
  apply third_norm_seed hp h13 ho he hl hu h
  intro hz
  exact h.2 ((third_zero_858_iff hp h13 (Nat.odd_iff.mpr ho).pow h.1 hz).mpr hs)

/-- A fixed congruence seed works throughout all odd multiples
of its index, in whichever third-band height is available. -/
theorem third_norm_858_multiple {d m p e : ℕ} (hp : p.Prime) (h13 : 13 < p)
    (ho : m % 2 = 1) (he : 0 < e) (hl : 3*p^e ≤ m^2) (hu : m^2 < 4*p^e)
    (hd : d ∣ m^2) (h : ThirdNormCandidate d p) (hs : IsSquare (858:ZMod p)) :
    ThirdDetects m p := by
  apply third_norm_858 hp h13 ho he hl hu _ hs
  obtain ⟨k,hk⟩ := hd
  have hodd : Odd (d*k) := hk ▸ (Nat.odd_iff.mpr ho).pow
  obtain ⟨j,rfl⟩ := (Nat.odd_mul.mp hodd).2
  have hi : d*(2*j+1)/2+1 = d*j+(d/2+1) := by
    rw [show d*(2*j+1) = 2*(d*j)+d by ring]
    omega
  rw [hk]
  refine ⟨by rw [pow_mul, h.1, one_pow], ?_⟩
  rw [hi,pow_add,pow_mul,h.1,one_pow,one_mul]
  exact h.2

end Yamamura.Research.OddSquare
