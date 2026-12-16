module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.SecondBandCoefficients
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! # First-band signs of arbitrary products of the actual integer resultants -/

@[expose] public section
namespace Yamamura.Research.FirstBandPackets

open Polynomial ClearedTruncatedLog

/-- A packet at the same degree and with the same denominator as the full product. -/
noncomputable def packet (n b : ℕ) : ℤ :=
  (cyclotomic b ℤ).resultant (integralPoly n (denominator n))

private theorem first_digit {p n e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < 2 * p ^ e) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (integralPoly n (denominator n)).map (Int.castRingHom (ZMod p)) =
        C c * X ^ (p ^ e) := by
  let q := p ^ e
  let L := denominator n
  have hq : 0 < q := Nat.pow_pos hp.pos
  have hL : q ∣ L := dvd_bandLCM n q hq hl
  have hmax : ¬ p^(e+1) ∣ L := by
    apply prime_pow_not_dvd_bandLCM hp (by omega)
    rw [pow_succ, mul_comm]
    exact lt_of_lt_of_le hu (Nat.mul_le_mul_right _ hp.two_le)
  have hd {k : ℕ} (hk : k ∣ L) := prime_dvd_quotient_iff_not_pow_dvd hp hL hmax hk
  refine ⟨((L/q : ℕ) : ZMod p), ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (hd hL).mp h (dvd_refl _)
  have hc : (L : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p he.ne').trans hL)
  unfold integralPoly
  simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]
  simp only [map_natCast]
  change C (L : ZMod p) +
    (∑ i ∈ Finset.range n, C ((L/(i+1) : ℕ) : ZMod p) * X^(i+1)) = _
  rw [hc, C_0, zero_add, Finset.sum_eq_single_of_mem (q-1) (Finset.mem_range.mpr
    (show q-1 < n from by change q ≤ n at hl; omega)), Nat.sub_add_cancel hq]
  · rfl
  intro i hi hne
  have hi' := Finset.mem_range.mp hi
  have hz : ((L/(i+1) : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    apply (hd (dvd_bandLCM n (i+1) (by omega) hi')).mpr
    intro hv
    have hs := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_ne_zero i) hv
      (lt_of_le_of_lt hi' hu)
    change i+1 = q at hs
    omega
  rw [hz, C_0, zero_mul]

/-- The same coefficient works for every conductor. In particular the character
does not require a coprimality assumption on the degree or the conductor. -/
theorem simultaneous {p n e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < 2 * p ^ e) :
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ b : ℕ, 2 < b → (packet n b : ZMod p) = c ^ b.totient := by
  obtain ⟨c, hc, hmap⟩ := first_digit hp he hl hu
  refine ⟨c, hc, fun b hb => ?_⟩
  let A := integralPoly n (denominator n)
  let φ := Int.castRingHom (ZMod p)
  let : Fact p.Prime := ⟨hp⟩
  have hdeg : p ^ e ≤ A.natDegree := by
    have h := natDegree_map_le (f := φ) (p := A)
    change ((integralPoly n (denominator n)).map (Int.castRingHom (ZMod p))).natDegree ≤ _ at h
    rwa [hmap, natDegree_C_mul hc, natDegree_X_pow] at h
  change φ ((cyclotomic b ℤ).resultant A) = _
  rw [← resultant_map_map, map_cyclotomic, natDegree_cyclotomic]
  have hm : A.map φ = C c * X ^ (p ^ e) := hmap
  have htop : (cyclotomic b (ZMod p)).coeff b.totient = 1 := by
    simpa only [natDegree_cyclotomic] using (cyclotomic.monic b (ZMod p)).coeff_natDegree
  have hdrop := resultant_add_right_deg (cyclotomic b (ZMod p)) (X ^ (p ^ e))
    b.totient (p ^ e) (A.natDegree - p ^ e) (natDegree_X_pow_le _)
  rw [Nat.add_sub_of_le hdeg, htop, one_pow, one_mul] at hdrop
  rw [hm, resultant_C_mul_right, hdrop, resultant_X_pow_right _ _ _ (natDegree_cyclotomic _ _).le,
    cyclotomic_coeff_zero _ (by omega), ((Nat.totient_even hb).mul_right _).neg_one_pow,
    one_pow, mul_one, mul_one]

/-- Read a squarefree part, or any integral representative after extracting a
square, from a whole subproduct. This includes the empty product. -/
theorem character {p n e : ℕ} [hp : Fact p.Prime] (he : 0 < e)
    (hl : p ^ e ≤ n) (hu : n < 2 * p ^ e)
    {S : Finset ℕ} (hS : ∀ b ∈ S, 2 < b)
    {d z : ℤ} (h : ∏ b ∈ S, packet n b = d * z ^ 2) :
    legendreSym p d = 1 := by
  obtain ⟨c, hc, heq⟩ := simultaneous hp.out he hl hu
  have hprod : (d : ZMod p) * (z : ZMod p)^2 = c ^ (∑ b ∈ S, b.totient) := by
    rw [← Int.cast_pow, ← Int.cast_mul, ← h, Int.cast_prod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun b hb => heq b (hS b hb)
  have hne := mul_ne_zero_iff.mp (hprod.symm ▸ pow_ne_zero (∑ b ∈ S, b.totient) hc :
    (d : ZMod p) * (z : ZMod p)^2 ≠ 0)
  apply (legendreSym.eq_one_iff p hne.1).mpr
  have hev : Even (∑ b ∈ S, b.totient) :=
    Finset.even_sum _ fun b hb => Nat.totient_even (hS b hb)
  have hsq := (hev.isSquare_pow c).div (show IsSquare ((z : ZMod p)^2) from
    ⟨z, pow_two _⟩)
  rwa [← hprod, mul_div_cancel_right₀ _ hne.2] at hsq

end Yamamura.Research.FirstBandPackets
