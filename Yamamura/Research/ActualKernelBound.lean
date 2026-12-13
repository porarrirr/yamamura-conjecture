module

public import Yamamura.Research.FirstBandConductorSquare
public import Yamamura.Research.CheapKernel
public import Yamamura.Research.ResidualParity

/-! The actual cyclotomic resultant supplies every unit-square input of
the separate first-band estimate. No assumption on the contacts at other
primes or on other conductors is needed. -/

public section
namespace Yamamura.Research.CheapKernel
open Polynomial ClearedTruncatedLog EffectiveGrhNonsquare FirstBandConductorSquare

theorem first_band_kernel {n p k d : ℕ} {z : ℤ}
    (hk : 2 < k) (hp : p.Prime) (hl : n / 2 < p) (hu : p < n)
    (hT : (cyclotomic k ℤ).resultant (integralPoly n (denominator n)) = (d : ℤ)*z^2) :
    ¬p ∣ d ∧ IsSquare (d : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := conductor_first_band hp hu.le (by omega) hk
  dsimp only at h
  rw [hT, Int.cast_mul, Int.cast_natCast, Int.cast_pow] at h
  obtain ⟨hzero, u, heq⟩ := h
  have hd0 := left_ne_zero_of_mul hzero
  have hz0 : (z : ZMod p) ≠ 0 := by
    intro hz
    simp [hz] at hzero
  refine ⟨mt (ZMod.natCast_eq_zero_iff _ _).mpr hd0, u * (z : ZMod p)⁻¹, ?_⟩
  calc
    (d : ZMod p) = (d : ZMod p) * (z : ZMod p) ^ 2 * ((z : ZMod p)⁻¹)^2 := by
      field_simp
    _ = _ := by rw [heq]; ring

/-- Explicit conductor bound for the actual resultants. The residue
class and the two analytic estimates remain hypotheses. -/
theorem actual_log_kernel_bound (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {n k d : ℕ} {z : ℤ}
    (hn : 1284239^2 ≤ n) (hnp : ¬n.Prime) (hk : 2 < k)
    (hdsf : Squarefree d) (hdgt : 1 < d) (hdmod : d % 4 = 1)
    (hT : (cyclotomic k ℤ).resultant (integralPoly n (denominator n)) = (d : ℤ)*z^2) :
    Real.sqrt n < Real.log n * Real.log d :=
  log_kernel_bound hS hGM hn hnp hdsf hdgt hdmod (fun _ hp hl hu ↦
    first_band_kernel hk hp hl hu hT)

/-- In particular a nontrivial squarefree part of size at most n² is impossible. -/
theorem no_small_actual_kernel (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {n k d : ℕ} {z : ℤ}
    (hn : 1284239^2 ≤ n) (hnp : ¬n.Prime) (hk : 2 < k)
    (hdsf : Squarefree d) (hdgt : 1 < d) (hdmod : d % 4 = 1) (hsmall : d ≤ n^2)
    (hT : (cyclotomic k ℤ).resultant (integralPoly n (denominator n)) = (d : ℤ)*z^2) :
    False :=
  no_small_kernel hS hGM hn hnp hdsf hdgt hdmod hsmall (fun _ hp hl hu ↦
    first_band_kernel hk hp hl hu hT)

/-- A prime overlap in the explicit cheap range cannot represent even
one actual layer up to an integer square. Its mod-four input is the
layer congruence, not a choice of congruence for the prime. -/
theorem no_cheap_prime_overlap (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {n k D : ℕ} {z : ℤ}
    (hn : 1284239^2 ≤ n) (hnp : ¬n.Prime) (hk : 2 < k)
    (hD : D.Prime) (hsmall : D ≤ 10000000*n + 1)
    (h4 : (cyclotomic k ℤ).resultant (integralPoly n (denominator n)) % 4 = 1)
    (hT : (cyclotomic k ℤ).resultant (integralPoly n (denominator n)) = (D : ℤ)*z^2) :
    False := by
  have hdmod : D % 4 = 1 := by
    rw [hT, pow_two, Int.mul_emod, Int.mul_emod z z] at h4
    have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
    rcases hz with hz | hz | hz | hz <;> rw [hz] at h4 <;> norm_num at h4 <;> omega
  have hdle : D ≤ n^2 := by
    apply hsmall.trans
    have hbig : 10000001 ≤ n := by omega
    nlinarith [Nat.mul_le_mul_right n hbig]
  exact no_small_actual_kernel hS hGM hn hnp hk hD.squarefree hD.one_lt hdmod hdle hT

/-- For any square-factor extraction of the two layers, a nonsquare common
overlap of size at most n² prevents total cancellation. Neither s nor r
is assumed squarefree. The only analytic assumptions are the existing
bounds; the layer congruence and actual decomposition are explicit. -/
theorem no_small_nonsquare_overlap (hS : SchoenfeldPsiBound) (hGM : GrenieMolteniQuadBound)
    {n k a b r s : ℕ} (hn : 1284239^2 ≤ n) (hnp : ¬n.Prime) (hk : 2 < k)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hns : ¬ IsSquare (r.gcd s)) (hsmall : r.gcd s ≤ n^2)
    (h4 : (cyclotomic k ℤ).resultant (integralPoly n (denominator n)) % 4 = 1)
    (hT : (cyclotomic k ℤ).resultant (integralPoly n (denominator n)) =
      ((a * a * r : ℕ) : ℤ)) :
    ¬ IsSquare ((a * a * r) * (b * b * s)) := by
  intro hw
  have hu : IsSquare (r / r.gcd s) := by
    rw [Nat.isSquare_iff_even_factorization]
    intro p hp
    by_contra he
    exact (ResidualParity.residual_criterion ha hb hr hs).mpr
      ⟨p, hp, Or.inl (Nat.not_even_iff_odd.mp he)⟩ hw
  obtain ⟨u, hu⟩ := hu
  obtain ⟨t,d,hd,hsf⟩ := exists_sq_mul_squarefree (r.gcd s)
  have hd0 : 0 < d := Nat.pos_of_ne_zero hsf.ne_zero
  have hdgt : 1 < d := by
    by_contra hh
    have h1 : d = 1 := by omega
    exact hns ⟨t,by rw [← hd, h1, mul_one, pow_two]⟩
  have hdle : d ≤ n^2 := by
    have hg : 0 < r.gcd s := Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero hr)
    exact (Nat.le_of_dvd hg (show d ∣ r.gcd s by rw [← hd]; exact dvd_mul_left _ _)).trans hsmall
  have heq : (cyclotomic k ℤ).resultant (integralPoly n (denominator n)) =
      (d : ℤ) * ((a * u * t : ℕ) : ℤ)^2 := by
    have hdiv := Nat.div_mul_cancel (Nat.gcd_dvd_left r s)
    rw [hu, ← hd] at hdiv
    rw [hT, ← hdiv]
    push_cast
    ring
  have hdmod : d % 4 = 1 := by
    rw [heq, pow_two, Int.mul_emod, Int.mul_emod (↑(a*u*t : ℕ) : ℤ) _] at h4
    have hz : ((a*u*t : ℕ) : ℤ) % 4 = 0 ∨ ((a*u*t : ℕ) : ℤ) % 4 = 1 ∨
        ((a*u*t : ℕ) : ℤ) % 4 = 2 ∨ ((a*u*t : ℕ) : ℤ) % 4 = 3 := by omega
    rcases hz with hz | hz | hz | hz <;> rw [hz] at h4 <;> norm_num at h4 <;> omega
  exact no_small_actual_kernel hS hGM hn hnp hk hsf hdgt hdmod hdle heq

end Yamamura.Research.CheapKernel
