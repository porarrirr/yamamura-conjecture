module

public import Yamamura.Research.OddSquareConductor
public import Yamamura.Research.SecondBandCoefficients
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.CharP.Lemmas

/-! # Leading digits for arbitrary subsets of the actual cyclotomic conductors

The index set need not consist of prime powers. In particular, the same
leading digit can be tested against several conductors at once.
-/

@[expose] public section

namespace Yamamura.Research.ConductorBandSeparation

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct

noncomputable def digit (p j : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range j, C (((i+1 : ℕ) : ZMod p)⁻¹) * X ^ (i+1)

noncomputable def packet (n d : ℕ) : ℤ :=
  (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

noncomputable def test (p j d : ℕ) : ZMod p :=
  (cyclotomic d (ZMod p)).resultant (digit p j)

variable {p n e : ℕ} [Fact p.Prime]

private theorem digit_lt (hn : n < p^(e+1)) : n / p^e < p := by
  have hp : p.Prime := Fact.out
  rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), mul_comm, ← pow_succ]
  exact hn

/-- Reduction of the fixed integer polynomial, keeping even the case p ∣ n. -/
theorem map_integral (he : 0 < e) (hl : p^e ≤ n) (hu : n < p^(e+1)) :
    (integralPoly n (denominator n)).map (Int.castRingHom (ZMod p)) =
      C ((denominator n / p^e : ℕ) : ZMod p) * digit p (n / p^e) ^ (p^e) := by
  have hp : p.Prime := Fact.out
  let q := p^e
  let L := denominator n
  have hq : 0 < q := pow_pos hp.pos _
  have hD : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ L := dvd_bandLCM n
  have hmax : ¬ p^(e+1) ∣ L := prime_pow_not_dvd_bandLCM hp (by omega) hu
  have hdq := hD q hq hl
  have hL : (L : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((dvd_pow_self p he.ne').trans hdq)
  have hbound (i : ℕ) (hi : i ∈ Finset.range (n/q)) : (i+1)*q ≤ n :=
    (Nat.le_div_iff_mul_le hq).mp (Finset.mem_range.mp hi)
  have hpos (i : ℕ) : 0 < (i+1)*q := Nat.mul_pos (Nat.succ_pos i) hq
  simp only [integralPoly, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  simp only [map_natCast, digit, sum_pow_char_pow, mul_pow, ← C_pow, ZMod.pow_card_pow, ← pow_mul, Finset.mul_sum]
  change C (L : ZMod p) + (∑ i ∈ Finset.range n,
    C ((L/(i+1) : ℕ) : ZMod p) * X ^ (i+1)) =
    ∑ i ∈ Finset.range (n/q), C ((L/q : ℕ) : ZMod p) *
      (C (((i+1 : ℕ) : ZMod p)⁻¹) * X ^ ((i+1)*q))
  rw [hL, C_0, zero_add]
  symm
  apply Finset.sum_of_injOn (fun i => (i+1)*q-1)
  · intro i _ j _ hij
    change (i+1)*q-1 = (j+1)*q-1 at hij
    have := hpos i
    have := hpos j
    have heq : (i+1)*q = (j+1)*q := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hq heq)
  · intro i hi
    change (i+1)*q-1 ∈ Finset.range n
    exact Finset.mem_range.mpr (by have := hbound i hi; have := hpos i; omega)
  · intro k hk hmiss
    have hnd : ¬ q ∣ k+1 := by
      rintro ⟨b, hb⟩
      rw [mul_comm] at hb
      have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      apply hmiss
      refine ⟨b-1, Finset.mem_range.mpr ?_, ?_⟩
      · have hle := (Nat.le_div_iff_mul_le hq).mpr
          (show b*q ≤ n from hb ▸ (show k+1 ≤ n from Finset.mem_range.mp hk))
        omega
      · change (b-1+1)*q-1 = k
        rw [Nat.sub_add_cancel (by omega : 1 ≤ b), ← hb, Nat.add_sub_cancel]
    have hzero : ((L / (k+1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr
        ((prime_dvd_quotient_iff_not_pow_dvd hp hdq hmax
          (hD (k+1) (by omega) (Finset.mem_range.mp hk))).mpr hnd)
    rw [hzero, C_0, zero_mul]
  · intro i hi
    have hi' : i+1 < p := lt_of_le_of_lt (Finset.mem_range.mp hi) (digit_lt hu)
    have hne : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hi'
    have hdiv : L / q = L / ((i+1)*q) * (i+1) := by
      apply Nat.eq_of_mul_eq_mul_right hq
      rw [Nat.div_mul_cancel hdq, mul_assoc, Nat.div_mul_cancel (hD _ (hpos i) (hbound i hi))]
    have hc : ((L / q : ℕ) : ZMod p) * ((i+1 : ℕ) : ZMod p)⁻¹ =
        ((L / ((i+1)*q) : ℕ) : ZMod p) := by
      rw [← div_eq_mul_inv, div_eq_iff hne, hdiv, Nat.cast_mul]
    rw [Nat.sub_add_cancel (hpos i), ← mul_assoc, ← C_mul, hc]

theorem digit_nonzero {j : ℕ} (hj : 0 < j) : digit p j ≠ 0 := by
  intro hz
  have h := congrArg (fun f : (ZMod p)[X] => f.coeff 1) hz
  simp only [digit, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hj)] at h
  · simp at h
  · intro i _ hi
    simp [hi]

/-- Mapping a monic resultant permits a drop in the right degree. -/
theorem cast_resultant (f g : ℤ[X]) (hf : f.Monic) :
    ((f.resultant g : ℤ) : ZMod p) =
      (f.map (Int.castRingHom (ZMod p))).resultant (g.map (Int.castRingHom (ZMod p))) := by
  let t := Int.castRingHom (ZMod p)
  change t (f.resultant g) = _
  rw [← resultant_map_map, hf.natDegree_map]
  have h := resultant_add_right_deg (f.map t) (g.map t) f.natDegree
    (g.map t).natDegree (g.natDegree - (g.map t).natDegree) le_rfl
  have hc : (f.map t).coeff f.natDegree = 1 := by
    rw [coeff_map, hf.coeff_natDegree, map_one]
  rw [Nat.add_sub_of_le natDegree_map_le, hc, one_pow, one_mul] at h
  exact h

private theorem scalar_ne_zero (hl : p^e ≤ n) (hu : n < p^(e+1)) :
    ((denominator n / p^e : ℕ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hD := dvd_bandLCM n _ (pow_pos hp.pos e) hl
  rw [Ne, ZMod.natCast_eq_zero_iff, show denominator n = bandLCM n from rfl,
    prime_dvd_quotient_iff_not_pow_dvd hp hD
      (prime_pow_not_dvd_bandLCM hp (by omega) hu) hD]
  exact not_not.mpr (dvd_refl _)

/-- The scalar is the same for all packets. No splitting or coprimality
hypothesis is imposed on the conductor. -/
theorem packet_mod (he : 0 < e) (hl : p^e ≤ n) (hu : n < p^(e+1)) (d : ℕ) :
    (packet n d : ZMod p) =
      ((denominator n / p^e : ℕ) : ZMod p)^d.totient * test p (n / p^e) d := by
  have hp : p.Prime := Fact.out
  have hq := pow_pos hp.pos e
  have hd : 0 < n / p^e := Nat.div_pos hl hq
  have hc := scalar_ne_zero hl hu
  unfold packet test
  rw [cast_resultant _ _ (cyclotomic.monic _ _), map_cyclotomic, map_integral he hl hu,
    natDegree_C_mul hc, resultant_C_mul_right, resultant_pow_right _ _ _ _ le_rfl
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (digit_nonzero hd))), ZMod.pow_card_pow,
    natDegree_cyclotomic]

private theorem cancel_square {x y : ZMod p} (hx : x ≠ 0) (hs : IsSquare x)
    (h : IsSquare (x*y)) : IsSquare y := by
  have h' := h.mul hs.inv
  rwa [mul_comm x, mul_assoc, mul_inv_cancel₀ hx, mul_one] at h'

/-- A negative digit product excludes a square of the corresponding
actual packet product. -/
theorem nonsquare_product (he : 0 < e) (hl : p^e ≤ n) (hu : n < p^(e+1))
    {s : Finset ℕ} (hs : ∀ d ∈ s, 2 < d)
    (ht : ¬ IsSquare (∏ d ∈ s, test p (n / p^e) d)) :
    ¬ IsSquare (∏ d ∈ s, packet n d) := by
  have hc := scalar_ne_zero hl hu
  intro h
  have h' := h.map (Int.castRingHom (ZMod p))
  simp only [map_prod, Int.coe_castRingHom, packet_mod he hl hu, Finset.prod_mul_distrib] at h'
  apply ht
  exact cancel_square (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hc)
    (Finset.isSquare_prod _ fun d hd => (Nat.totient_even (hs d hd)).isSquare_pow _) h'

/-- Each row separates one conductor from all smaller selected ones.
The test prime and height may depend on the row, but not on the subset. -/
def Separates (n : ℕ) (s : Finset ℕ) : Prop :=
  ∀ d ∈ s, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p^e ≤ n ∧ n < p^(e+1) ∧
    ¬ IsSquare (test p (n / p^e) d) ∧
    ∀ b ∈ s, b < d → test p (n / p^e) b ≠ 0 ∧ IsSquare (test p (n / p^e) b)

theorem triangular_separation {s : Finset ℕ} (hs : ∀ d ∈ s, 2 < d)
    (h : Separates n s) {u : Finset ℕ} (hu : u ⊆ s) (hne : u.Nonempty) :
    ¬ IsSquare (∏ d ∈ u, packet n d) := by
  let d := u.max' hne
  have hd : d ∈ u := u.max'_mem hne
  obtain ⟨r, k, hr, hk, hlo, hhi, hns, hrest⟩ := h d (hu hd)
  let : Fact r.Prime := ⟨hr⟩
  apply nonsquare_product hk hlo hhi (fun i hi => hs i (hu hi))
  rw [← Finset.prod_erase_mul _ _ hd]
  have haux (i : ℕ) (hi : i ∈ u.erase d) := by
    obtain ⟨hne', hi'⟩ := Finset.mem_erase.mp hi
    exact hrest i (hu hi') (lt_of_le_of_ne (u.le_max' _ hi') hne')
  exact fun hsq => hns (cancel_square
    (Finset.prod_ne_zero_iff.mpr fun i hi => (haux i hi).1)
    (Finset.isSquare_prod _ fun i hi => (haux i hi).2) hsq)

/-- A negative product on the entire set gives the fixed group conclusion.
In particular this does not require the stronger triangular premise. -/
theorem symmetric_of_digit {m : ℕ} (hm : 3 ≤ m) (ho : m % 2 = 1)
    (he : 0 < e) (hl : p^e ≤ m^2) (hu : m^2 < p^(e+1))
    (ht : ¬ IsSquare (∏ d ∈ (m^2).divisors.erase 1, test p (m^2 / p^e) d)) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) := by
  apply (OddSquare.galois_iff hm).mpr
  intro hdisc
  have hsq := Rat.isSquare_intCast_iff.mp
    (conductorProduct_isSquare_of_discr_isSquare (pow_two m) (Nat.odd_iff.mpr ho) hdisc)
  apply nonsquare_product he hl hu _ ht hsq
  intro d hd
  obtain ⟨hne, hd'⟩ := Finset.mem_erase.mp hd
  obtain ⟨hdv, hpos⟩ := Nat.mem_divisors.mp hd'
  have hdpos := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hpos)
  have hh : Odd d := Odd.of_dvd_nat ((Nat.odd_iff.mpr ho).pow (n:=2)) hdv
  have := Nat.odd_iff.mp hh
  omega

end Yamamura.Research.ConductorBandSeparation
