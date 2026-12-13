module

public import Mathlib.NumberTheory.Chebyshev
public import Yamamura.Research.PacketCollisionLedger

public section

namespace Yamamura.Research.DyadicPacketWeight
open scoped BigOperators

/-- Every positive index through the degree divides the clearing denominator. -/
theorem index_dvd_lcmUpto {n i : ℕ} (hi0 : 0 < i) (hin : i ≤ n) :
    i ∣ Nat.lcmUpto n := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hi0, hin⟩)

/-- Exactly the maximal prime-power band survives in the cleared coefficients. -/
theorem leading_band_lcm_quotient {n e i p : ℕ} (hp : p.Prime)
    (ha : p ^ e ≤ n) (hb : n < p ^ (e+1)) (hi0 : 0 < i) (hin : i ≤ n) :
    ¬ p ∣ Nat.lcmUpto n / i ↔ p ^ e ∣ i := by
  have hdiv := index_dvd_lcmUpto hi0 hin
  have hnon : Nat.lcmUpto n / i ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos n) hdiv) hi0).ne'
  have hv : (Nat.lcmUpto n).factorization p = e :=
    (Nat.factorization_lcmUpto n hp).trans (Nat.log_eq_of_pow_le_of_lt_pow ha hb)
  have hvdiv : (Nat.lcmUpto n / i).factorization p = e - i.factorization p := by
    rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, hv]
  rw [hp.pow_dvd_iff_le_factorization hi0.ne']
  constructor
  · intro h
    have hz : (Nat.lcmUpto n / i).factorization p = 0 :=
      (Nat.factorization_eq_zero_iff _ _).2 (Or.inr (Or.inl h))
    omega
  · intro h hpd
    have hpos := hp.factorization_pos_of_dvd hnon hpd
    omega

/-- In characteristic two the cleared harmonic weight is one monomial. -/
theorem dyadic_normalized_eval {R : Type*} [CommRing R] [CharP R 2]
    {n e : ℕ} (hn2 : 2 ≤ n) (ha : 2 ^ e ≤ n) (hb : n < 2 ^ (e+1)) (x : R) :
    (Nat.lcmUpto n : R) +
      ∑ i ∈ Finset.Icc 1 n, ((Nat.lcmUpto n / i : ℕ) : R) * x ^ i = x ^ (2 ^ e) := by
  let h := 2 ^ e
  have hpos : 0 < h := by positivity
  have hmem : h ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hpos, ha⟩
  have hnlt : n < 2 * h := by simpa [h, pow_succ, mul_comm] using hb
  have hL0 : (Nat.lcmUpto n : R) = 0 :=
    (CharP.cast_eq_zero_iff R 2 _).2 (index_dvd_lcmUpto (by decide) hn2)
  have hnot : ¬ 2 ∣ Nat.lcmUpto n / h :=
    (leading_band_lcm_quotient Nat.prime_two ha hb hpos ha).mpr dvd_rfl
  have hrem : (Nat.lcmUpto n / h) % 2 = 1 := by
    have hz : (Nat.lcmUpto n / h) % 2 ≠ 0 := by
      simpa only [Nat.dvd_iff_mod_eq_zero] using hnot
    omega
  have hL1 : ((Nat.lcmUpto n / h : ℕ) : R) = 1 := by
    rw [CharP.cast_eq_mod R 2, hrem, Nat.cast_one]
  rw [hL0, zero_add]
  calc
    _ = ((Nat.lcmUpto n / h : ℕ) : R) * x ^ h := by
      apply Finset.sum_eq_single_of_mem h hmem
      intro i hi hih
      obtain ⟨hi0, hin⟩ := Finset.mem_Icc.mp hi
      have hdiv : 2 ∣ Nat.lcmUpto n / i := by
        by_contra hbad
        have hid : h ∣ i :=
          (leading_band_lcm_quotient Nat.prime_two ha hb hi0 hin).mp hbad
        exact hih (PacketCollisionLedger.unique_positive_band_multiple hi0 hin hnlt hid)
      rw [(CharP.cast_eq_zero_iff R 2 _).mpr hdiv, zero_mul]
    _ = x ^ (2 ^ e) := by rw [hL1, one_mul]

/-- Consequently no positive-order root is a contact in characteristic two. -/
theorem dyadic_no_contact {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    {n e : ℕ} (hn2 : 2 ≤ n) (ha : 2 ^ e ≤ n) (hb : n < 2 ^ (e+1))
    {x : R} (hx : x ^ n = 1) :
    (Nat.lcmUpto n : R) +
      ∑ i ∈ Finset.Icc 1 n, ((Nat.lcmUpto n / i : ℕ) : R) * x ^ i ≠ 0 := by
  rw [dyadic_normalized_eval hn2 ha hb]
  exact PacketCollisionLedger.monomial_weight_ne_zero (by omega) hx _

/-- In the actual degree 231², the binary stationary roots give no contacts. -/
theorem degree_53361_no_dyadic_contact {R : Type*} [CommRing R] [IsDomain R] [CharP R 2]
    {x : R} (hx : x ^ (53361 : ℕ) = 1) :
    (Nat.lcmUpto 53361 : R) +
      ∑ i ∈ Finset.Icc 1 53361, ((Nat.lcmUpto 53361 / i : ℕ) : R) * x ^ i ≠ 0 := by
  exact dyadic_no_contact (e := 15) (by decide) (by decide) (by decide) hx

end Yamamura.Research.DyadicPacketWeight
