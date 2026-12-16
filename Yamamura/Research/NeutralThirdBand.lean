module

public import Yamamura.Research.Band3Inert
public import Yamamura.Research.OddSquareReduction
import all Yamamura.Research.OddSquareReduction
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # An odd half-period in the third band

The two roots of X²+3X+12 have norm 12. When this is a nonsquare
and the quadratic is inert, a shift by (p²-1)/2 negates *both* roots.
The same shift fixes every nonzero scalar. This distinguishes the
two lifts of a neutral exponent without a search for root orders. -/

@[expose] public section
namespace Yamamura.Research.OddSquare.NeutralThirdBand

/-- For odd p, this is (p²-1)/2. -/
def half (p : ℕ) : ℕ := (p+1)*(p/2)

/-- Euler tests on three constants, independent of the degree. -/
def Signs (p : ℕ) : Prop :=
  (-39 : ZMod p)^(p/2) = -1 ∧ (12 : ZMod p)^(p/2) = -1 ∧
  (55 : ZMod p)^(p/2) = -1

/-- A prime-power exponent followed by an odd number of half-periods. -/
def Shift (n p : ℕ) : Prop := ∃ i u : ℕ, Odd u ∧ n = p^i + half p * u

private theorem negates {F : Type*} [Field F] {p : ℕ} {A B : F}
    (hm : A*B = 12) (hA : A^p = B) (hn : (12 : F)^(p/2) = -1) :
    A^(half p) = -1 := by
  rw [half, pow_mul, pow_succ, hA, mul_comm B, hm, hn]

/-- In the algebraic closure the integral Lucas roots are (-3 ± √(-39))/2.
This uses the same discriminant calculation as the certificate in #905. -/
private theorem shifted_trace {p n : ℕ} [Fact p.Prime] (hp : 13 < p)
    (hd : (-39 : ZMod p)^(p/2) = -1) (hn : (12 : ZMod p)^(p/2) = -1)
    {i u : ℕ} (hs : n = p^i + half p * u) :
    (lucas3 n : ZMod p) = -3 * (-1)^u := by
  let F := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) F
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have heq : p = 2*(p/2)+1 := by have := Nat.odd_iff.mp ho; omega
  have h2 : (2 : F) ≠ 0 := by
    change ((2 : ℕ) : F) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-39 : F) (by decide : 0 < 2)
  have hsign : (-39 : F)^(p/2) = -1 := by
    simpa only [map_pow, map_neg, map_ofNat, map_one] using congrArg f hd
  have hnorm : (12 : F)^(p/2) = -1 := by
    simpa only [map_pow, map_neg, map_ofNat, map_one] using congrArg f hn
  have hzp : z^p = -z := by
    calc z^p = z^(2*(p/2)+1) := congrArg (z ^ ·) heq
         _ = -z := by rw [pow_succ, pow_mul, hz, hsign, neg_one_mul]
  have h2p : (2 : F)^p = 2 := by
    simpa only [map_pow, map_neg, map_ofNat, map_one] using congrArg f (ZMod.pow_card (2 : ZMod p))
  have h3p (i : ℕ) : (-3 : F)^(p^i) = -3 := by
    simpa only [map_pow, map_neg, map_ofNat, map_one] using congrArg f (ZMod.pow_card_pow (n := i) (-3 : ZMod p))
  have h3 : (-3 : F)^p = -3 := by simpa only [pow_one] using h3p 1
  let A := (-3+z)/2
  let B := (-3-z)/2
  have hsum : A+B = -3 := by unfold A B; field_simp; ring
  have hmul : A*B = 12 := by unfold A B; field_simp; linear_combination -hz
  have hA : A^p = B := by
    unfold A B
    rw [div_pow, add_pow_char _ _ p, h3, hzp, h2p, sub_eq_add_neg]
  have hB : B^p = A := by
    unfold A B
    rw [div_pow, sub_eq_add_neg, add_pow_char _ _ p, h3, ho.neg_pow, hzp, h2p, neg_neg]
  apply f.injective
  rw [map_intCast, map_mul, map_pow, map_neg, map_neg, map_one, map_ofNat,
    (third_trace hsum hmul n).1, hs]
  rw [pow_add, pow_add, pow_mul A (half p), pow_mul B (half p),
    negates hmul hA hnorm, negates ((mul_comm B A).trans hmul) hB hnorm,
    ← add_mul, ← add_pow_char_pow _ _ p i, hsum, h3p]

private theorem scalar {p : ℕ} [Fact p.Prime] (hp : 13 < p) {a : ZMod p}
    (ha : a ≠ 0) : a^(half p) = 1 := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  have heq : half p = (p-1)*(p/2+1) := by
    rw [half, show p+1 = (p/2+1)*2 by omega, show p-1 = 2*(p/2) by omega]
    ring
  rw [heq, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow]

/-- The second-band expression is 9. The third-band expression, with its
denominator cleared by a square, is 121 for even shifts and 55 for odd
shifts. The two size windows for the same p are disjoint. -/
theorem value {p n : ℕ} (hp : p.Prime) (h13 : 13 < p)
    (hd : (-39 : ZMod p)^(p/2) = -1) (hn : (12 : ZMod p)^(p/2) = -1)
    {i u : ℕ} (hs : n = p^i + half p * u) :
    3 * ((2 : ZMod p)^n + 1) = 9 ∧
    11 * (6^n + 2^n - (lucas3 n : ZMod p)) = 11 * (8 + 3 * (-1)^u) := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    change ((6 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  rw [shifted_trace h13 hd hn hs, hs]
  simp only [pow_add, pow_mul (6 : ZMod p) (half p), pow_mul (2 : ZMod p) (half p),
    scalar h13 h6, scalar h13 h2, ZMod.pow_card_pow]
  constructor <;> ring

/-- The sign gives an actual witness for the full polynomial. -/
theorem detects {m p e : ℕ} (hp : p.Prime) (h13 : 13 < p)
    (he : 0 < e) (hl : 3*p^e ≤ m^2) (hu : m^2 < 4*p^e)
    (h : Signs p) (hs : Shift (m^2) p) : ThirdDetects m p := by
  let : Fact p.Prime := ⟨hp⟩
  apply third_of_lucas hp (by omega) he hl hu
  obtain ⟨i,u,hu',hs'⟩ := hs
  rw [(value hp h13 h.1 h.2.1 hs').2, hu'.neg_pow, one_pow,
    show (11 : ZMod p) * (8 + 3 * -1) = 55 by ring]
  have hh := h.2.2
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rintro ⟨x,hx⟩
  rw [hx, ← pow_two, ← pow_mul, show 2*(p/2) = p-1 by omega] at hh
  by_cases h0 : x = 0
  · rw [h0, zero_pow (by omega)] at hh
    exact one_ne_zero (neg_eq_zero.mp hh.symm)
  rw [ZMod.pow_card_sub_one_eq_one h0] at hh
  have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact h2 (by push_cast; linear_combination hh)

/-- Multiplying the root by a power of the witness prime preserves the
odd shift. This includes ramification in every positive layer. -/
theorem tower {m p e : ℕ} (hp : p.Prime) (h13 : 13 < p) (hm : 3 ≤ m)
    (ho : m % 2 = 1) (he : 0 < e) (hl : 3*p^e ≤ m^2) (hu : m^2 < 4*p^e)
    (h : Signs p) (hs : Shift (m^2) p) (a : ℕ) :
    ¬ IsSquare (truncatedLog ((m*p^a)^2)).discr ∧
    Nonempty ((truncatedLog ((m*p^a)^2)).Gal ≃* Equiv.Perm (Fin ((m*p^a)^2))) := by
  have hpodd := hp.odd_of_ne_two (by omega)
  have hm' : 3 ≤ m*p^a := hm.trans (Nat.le_mul_of_pos_right m (pow_pos hp.pos a))
  have ho' := Nat.odd_iff.mp ((Nat.odd_iff.mpr ho).mul (hpodd.pow (n := a)))
  have ht : ThirdDetects (m*p^a) p := by
    apply detects (e := e+a*2) hp h13 (by omega) _ _ h
    · obtain ⟨i,u,hu',hs'⟩ := hs
      refine ⟨i+a*2, u*p^(a*2), hu'.mul hpodd.pow, ?_⟩
      rw [mul_pow, ← pow_mul, hs', add_mul, mul_assoc, pow_add]
    · rw [pow_add, ← mul_assoc, mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_right _ hl
    · rw [pow_add, ← mul_assoc, mul_pow, ← pow_mul]
      exact Nat.mul_lt_mul_of_pos_right hu (pow_pos hp.pos _)
  exact ⟨ht.nonsquare ho', ht.symmetric hm' ho'⟩

/-- The old residual condition, further excluding these odd shifts. -/
def Remaining (m : ℕ) : Prop :=
  Residual m ∧ ¬ ∃ p e : ℕ, p.Prime ∧ 13 < p ∧ 0 < e ∧
    3*p^e ≤ m^2 ∧ m^2 < 4*p^e ∧ Signs p ∧ Shift (m^2) p

/-- No assertion about the size or nonemptiness of Remaining is used. -/
theorem symmetric_iff_remaining :
    (∀ m : ℕ, 3 ≤ m → m % 2 = 1 →
      Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2)))) ↔
    (∀ m : ℕ, Remaining m → ¬ IsSquare (truncatedLog (m^2)).discr) := by
  rw [symmetric_iff_residual]
  refine ⟨fun h m hm => h m hm.1, ?_⟩
  intro h m hm
  by_cases hx : Remaining m
  · exact h m hx
  unfold Remaining at hx
  rw [and_iff_right hm, not_not] at hx
  obtain ⟨p,e,hp,h13,he,hl,hu,hs,hd⟩ := hx
  exact (detects hp h13 he hl hu hs hd).nonsquare hm.2.1

/-- A prime root in the third dyadic quarter, above the verified prefix.
It is separately detected in band two at 59. -/
theorem example_tower (a : ℕ) :
    ¬ IsSquare (truncatedLog ((2643241*113^a)^2)).discr ∧
    Nonempty ((truncatedLog ((2643241*113^a)^2)).Gal ≃*
      Equiv.Perm (Fin ((2643241*113^a)^2))) :=
  tower (e := 6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by unfold Signs; decide +kernel)
    ⟨0, 1094411495, ⟨547205747, rfl⟩, by decide⟩ a

end Yamamura.Research.OddSquare.NeutralThirdBand
