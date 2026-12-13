module

public import Yamamura.Research.SecondBandCoefficients
public import Yamamura.Research.ClearedTruncatedLog
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic

/-! A second-band test for an individual conductor, not just the product.
It also allows (p=3), where the usual formula for the full product involves
a denominator that vanishes in the residue field. -/

public section
namespace Yamamura.Research.SecondBandSingleConductor
open Polynomial ClearedTruncatedLog

theorem resultant_mod_second_band {n p e d : ℕ} [Fact p.Prime]
    (he : 0 < e) (hp3 : 3 ≤ p) (hl : 2*p^e ≤ n) (hu : n < 3*p^e)
    (hd : 2 < d) :
    let c : ZMod p := ((denominator n / (2*p^e) : ℕ) : ZMod p)
    c ≠ 0 ∧
    (((cyclotomic d ℤ).resultant (integralPoly n (denominator n)) : ℤ) : ZMod p) =
      c^d.totient * (cyclotomic d (ZMod p)).eval (-2) := by
  dsimp only
  let K := ZMod p
  let t := p^e
  let A := integralPoly n (denominator n)
  let f := cyclotomic d K
  let c : K := ((denominator n / (2*t) : ℕ) : K)
  let B : K[X] := C c * (X * (X - C (-2)))
  have hp : p.Prime := Fact.out
  have ht : 0 < t := Nat.pow_pos hp.pos
  have hD : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ denominator n := dvd_bandLCM n
  have hmax : ¬ p^(e+1) ∣ denominator n := by
    apply prime_pow_not_dvd_bandLCM hp (by omega)
    rw [pow_succ]
    exact hu.trans_le (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left t hp3)
  have hc : c ≠ 0 := by
    intro hz
    have hv := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have H := (prime_dvd_quotient_iff_not_pow_dvd hp
      (hD t ht (by omega)) hmax (hD (2*t) (by omega) hl)).mp hv
    exact H ⟨2, Nat.mul_comm _ _⟩
  refine ⟨hc, ?_⟩
  have hA : A.map (Int.castRingHom K) = B^t :=
    secondBandIntegral_map he hl hu hD hmax
  have hB : B.natDegree = 2 := by
    change (C c * (X * (X - C (-2)))).natDegree = 2
    rw [natDegree_C_mul hc, natDegree_mul X_ne_zero (X_sub_C_ne_zero _),
      natDegree_X, natDegree_X_sub_C]
  have hC : B.leadingCoeff = c := by
    change (C c * (X * (X - C (-2)))).leadingCoeff = c
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul, leadingCoeff_X,
      leadingCoeff_X_sub_C, mul_one, mul_one]
  have hBt : (B^t).natDegree = 2*t := by rw [natDegree_pow,hB,mul_comm]
  have hle : 2*t ≤ A.natDegree := by
    have h := Polynomial.natDegree_map_le (p := A) (f := Int.castRingHom K)
    rwa [hA,hBt] at h
  have hmon : f.Monic := cyclotomic.monic d K
  have hf : (cyclotomic d ℤ).natDegree = f.natDegree := by
    simp [f, natDegree_cyclotomic]
  have heven : Even f.natDegree := by simpa [f,natDegree_cyclotomic] using Nat.totient_even hd
  have heq : (Int.castRingHom K) ((cyclotomic d ℤ).resultant A) =
      f.resultant B f.natDegree 2 := by
    rw [← resultant_map_map, map_cyclotomic, hA, hf]
    change f.resultant (B^t) f.natDegree A.natDegree = _
    have hpad := resultant_add_right_deg f (B^t) f.natDegree (2*t)
      (A.natDegree-2*t) hBt.le
    change _ = f.leadingCoeff ^ _ * _ at hpad
    rw [Nat.add_sub_of_le hle, hmon.leadingCoeff, one_pow, one_mul] at hpad
    have hpw := resultant_pow_right (f:=f) (g:=B) (m:=f.natDegree) (n:=t)
      le_rfl (by rw [hC]; exact pow_ne_zero _ hc)
    change f.resultant (B^t) f.natDegree (B^t).natDegree =
      (f.resultant B f.natDegree B.natDegree)^t at hpw
    rw [hB,hBt] at hpw
    rw [hpad, hpw]
    exact ZMod.pow_card_pow _
  change (Int.castRingHom K) ((cyclotomic d ℤ).resultant A) = _
  rw [heq]
  change f.resultant (C c * (X * (X - C (-2)))) f.natDegree 2 = _
  rw [resultant_C_mul_right]
  have hm := resultant_mul_right f X (X - C (-2)) f.natDegree le_rfl
  rw [natDegree_X, natDegree_X_sub_C] at hm
  have hsign : (-1 : K)^f.natDegree = 1 := heven.neg_one_pow
  have hcoeff : f.coeff 0 = 1 := cyclotomic_coeff_zero K (by omega : 1 < d)
  have hx : f.resultant X f.natDegree 1 = 1 := by
    calc
      _ = f.resultant (X ^ 1) f.natDegree 1 := by rw [pow_one]
      _ = 1 := by
        rw [resultant_X_pow_right _ _ _ le_rfl]
        simp [hsign,hcoeff]
  rw [show (2:ℕ)=1+1 by decide, hm, hx, one_mul,
    resultant_X_sub_C_right _ _ _ le_rfl, hsign, one_mul]
  change c ^ f.natDegree * f.eval (-2) = c ^ d.totient * f.eval (-2)
  simp only [f,natDegree_cyclotomic]

/-- A nonsquare test on just one cyclotomic layer. -/
theorem individual_not_square {n p e d : ℕ} [Fact p.Prime]
    (he : 0 < e) (hp3 : 3 ≤ p) (hl : 2*p^e ≤ n) (hu : n < 3*p^e)
    (hd : 2 < d) (hns : ¬ IsSquare ((cyclotomic d (ZMod p)).eval (-2))) :
    ¬ IsSquare ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))) := by
  let c : ZMod p := ((denominator n/(2*p^e) : ℕ) : ZMod p)
  obtain ⟨hc,hr⟩ := resultant_mod_second_band he hp3 hl hu hd
  change c ≠ 0 at hc
  obtain ⟨m,hm⟩ := Nat.totient_even hd
  intro h
  have hh := h.map (Int.castRingHom (ZMod p))
  change IsSquare (((cyclotomic d ℤ).resultant (integralPoly n (denominator n)) : ℤ) : ZMod p) at hh
  rw [hr] at hh
  change IsSquare (c^d.totient * (cyclotomic d (ZMod p)).eval (-2)) at hh
  obtain ⟨u,hu'⟩ := hh
  apply hns
  refine ⟨u/c^m, ?_⟩
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc))).mpr
  rw [← pow_add, ← hm, mul_comm]
  exact hu'

/-- The (p=3) specialization gives a lower-layer witness even though the
whole-product expression with denominator 3 is unavailable in the field. -/
theorem lower_three_not_square {q e : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hq3 : q % 3 = 2) (he : 0 < e) (hl : 2*3^e ≤ q^2) (hu : q^2 < 3*3^e) :
    ¬ IsSquare ((cyclotomic q ℤ).resultant (integralPoly (q^2) (denominator (q^2)))) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact q.Prime := ⟨hq⟩
  apply individual_not_square (p:=3) he le_rfl hl hu hq2
  rw [show (-2 : ZMod 3) = 1 by decide, eval_one_cyclotomic_prime,
    ← ZMod.natCast_mod q 3, hq3]
  decide

end Yamamura.Research.SecondBandSingleConductor
