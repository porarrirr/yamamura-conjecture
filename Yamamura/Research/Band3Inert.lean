module

public import Yamamura.Research.OddSquareCriterion
public import Yamamura.Research.BandResultants
import all Yamamura.Research.BandResultants
import all Yamamura.Research.SecondBandCoefficients
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.IntervalCases

/-! # Actual third-band seeds, including ramified leading primes

The character test below does not divide by 11. It also applies when the
witness prime divides the degree. No assumption on the size of the conductor
is used. The existence of a witness for every residual root is open. -/

@[expose] public section
namespace Yamamura.Research.OddSquare

open Polynomial

/-- The integral third-band auxiliary value. -/
noncomputable def thirdValue (n : ℕ) : ℤ :=
  (geomPoly ℤ n).resultant (quad3 ℤ) (n-1) 2

/-- The actual third leading digit. Zero is a square, not a certificate. -/
def ThirdDetects (m p : ℕ) : Prop :=
  p.Prime ∧ 5 ≤ p ∧ (∃ e : ℕ, 0 < e ∧ 3*p^e ≤ m^2 ∧ m^2 < 4*p^e) ∧
    ¬ IsSquare (thirdValue (m^2) : ZMod p)

private theorem digit_ne_zero {p : ℕ} (h5 : 5 ≤ p) (a : ℕ) (h1 : 1 ≤ a) (h3 : a ≤ 3) :
    (a : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h1 (by omega)

private theorem third_reduce {p e n L : ℕ} [Fact p.Prime]
    (h5 : 5 ≤ p) (he : 0 < e) (hl : 3*p^e ≤ n) (hu : n < 4*p^e)
    (hD : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ L) (hmax : ¬ p^(e+1) ∣ L) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (bandIntegral n L).map (Int.castRingHom (ZMod p)) =
        C c * (X * quad3 (ZMod p))^(p^e) := by
  let q := p^e
  let K := ZMod p
  have hp : p.Prime := Fact.out
  have hq : 0 < q := Nat.pow_pos hp.pos
  change 3*q ≤ n at hl
  change n < 4*q at hu
  have hdq : q ∣ L := hD q hq (by omega)
  have hpL : p ∣ L := (dvd_pow_self p he.ne').trans hdq
  have hcL : (L : K) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpL
  let a (i : ℕ) : K := ((L/i : ℕ) : K)
  have h2 : (2 : K) ≠ 0 := digit_ne_zero h5 2 (by decide) (by decide)
  have h3 : (3 : K) ≠ 0 := digit_ne_zero h5 3 (by decide) (by decide)
  have h6 : (6 : K) ≠ 0 := by
    rw [show (6 : K) = 2 * 3 by norm_num]
    exact mul_ne_zero h2 h3
  have haq : a q ≠ 0 := by
    intro h
    exact (prime_dvd_quotient_iff_not_pow_dvd hp hdq hmax hdq).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h) (dvd_refl _)
  let c := a q / 6
  refine ⟨c, div_ne_zero haq h6, ?_⟩
  have h6c : a q = c * 6 := (div_mul_cancel₀ _ h6).symm
  have hmul (j : ℕ) (hj : 0 < j) (hj3 : j ≤ 3) : a q = j * a (j*q) := by
    have hd : j*q ∣ L := hD _ (Nat.mul_pos hj hq)
      ((Nat.mul_le_mul_right _ hj3).trans hl)
    have hi : L/q = j * (L/(j*q)) := by
      apply Nat.eq_of_mul_eq_mul_right hq
      rw [Nat.div_mul_cancel hdq, mul_comm j (L/(j*q)), mul_assoc,
        Nat.div_mul_cancel hd]
    unfold a
    rw [hi, Nat.cast_mul]
  have h3c : a (2*q) = c * 3 := by
    have h := hmul 2 (by decide) (by decide)
    rw [Nat.cast_two, h6c] at h
    apply mul_left_cancel₀ h2
    rw [← h]; ring
  have h2c : a (3*q) = c * 2 := by
    have h := hmul 3 (by decide) (by decide)
    rw [Nat.cast_ofNat, h6c] at h
    apply mul_left_cancel₀ h3
    rw [← h]; ring
  have hsum :
      (∑ i ∈ Finset.range n, C (a (i+1)) * X^(i+1)) =
      ∑ i ∈ ({q-1, 2*q-1, 3*q-1} : Finset ℕ), C (a (i+1)) * X^(i+1) := by
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]
      omega
    intro i hi hnot
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hz : a (i+1) = 0 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      apply (prime_dvd_quotient_iff_not_pow_dvd hp hdq hmax
        (hD _ (by omega) (by omega))).mpr
      rintro ⟨b, hb⟩
      change i+1 = q*b at hb
      have hb4 : b < 4 := by
        by_contra! hh
        have := Nat.mul_le_mul_left q hh
        omega
      interval_cases b <;> omega
    rw [hz, C_0, zero_mul]
  have hne : q-1 ∉ ({2*q-1, 3*q-1} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  have hne' : 2*q-1 ∉ ({3*q-1} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  unfold bandIntegral
  simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X]
  simp only [map_natCast]
  change C (L : K) + (∑ i ∈ Finset.range n, C (a (i+1)) * X^(i+1)) = _
  rw [hcL, C_0, zero_add, hsum, Finset.sum_insert hne,
    Finset.sum_insert hne', Finset.sum_singleton,
    show q-1+1 = q by omega, show 2*q-1+1 = 2*q by omega,
    show 3*q-1+1 = 3*q by omega, h2c, h3c, h6c]
  unfold quad3 q
  simp only [add_pow_char_pow _ _ p e, mul_pow, ← C_pow, ZMod.pow_card_pow,
    ← pow_mul, C_mul]
  ring

/-- The leading resultant and its exact scalar. In particular we do not
divide by 11, whose reduction can vanish. -/
theorem third_resultant_mod {p e j : ℕ} [Fact p.Prime]
    (h5 : 5 ≤ p) (he : 0 < e) (hl : 3*p^e ≤ 2*j+1) (hu : 2*j+1 < 4*p^e) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (((bandGeom ℤ j).resultant (bandIntegral (2*j+1) (bandLCM (2*j+1))) (2*j) (2*j+1) :
        ℤ) : ZMod p) = c^(2*j) * (thirdValue (2*j+1) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hmax : ¬ p^(e+1) ∣ bandLCM (2*j+1) := by
    apply prime_pow_not_dvd_bandLCM hp (by omega)
    rw [pow_succ, mul_comm (p^e) p]
    exact hu.trans_le (Nat.mul_le_mul_right _ (show 4 ≤ p by omega))
  obtain ⟨c,hc,hred⟩ := third_reduce h5 he hl hu (dvd_bandLCM _) hmax
  refine ⟨c, hc, ?_⟩
  let K := ZMod p
  let f := Int.castRingHom K
  let G := geomPoly K (2*j+1)
  let B := X * quad3 K
  have h2 : (2 : K) ≠ 0 := digit_ne_zero h5 2 (by decide) (by decide)
  have hQ : (quad3 K).natDegree = 2 := by
    unfold quad3
    have hlt : (C (3 : K) * X + C 6).natDegree < (C (2 : K) * X^2).natDegree := by
      rw [natDegree_C_mul h2, natDegree_X_pow]
      have hle : (C (3 : K) * X).natDegree ≤ 1 := by
        refine le_trans natDegree_mul_le ?_
        simp
      refine lt_of_le_of_lt (natDegree_add_le _ _) ?_
      simp [hle]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_C_mul h2,
      natDegree_X_pow]
  have hQ0 : quad3 K ≠ 0 := fun h => by simp [h] at hQ
  have hB : B.natDegree = 3 := by
    unfold B
    rw [natDegree_mul X_ne_zero hQ0, natDegree_X, hQ]
  have htop : G.coeff (2*j) = 1 := by
    unfold G geomPoly
    rw [Finset.sum_range_succ, coeff_add, coeff_X_pow, ite_eq_left rfl, finsetSum_coeff]
    suffices (∑ i ∈ Finset.range (2*j), ((X : K[X])^i).coeff (2*j)) = 0 by
      rw [this, zero_add]
    exact Finset.sum_eq_zero fun i hi => by
      rw [coeff_X_pow, ite_eq_right (ne_of_gt (Finset.mem_range.mp hi))]
  have hG : G.natDegree ≤ 2*j := by
    unfold G
    rw [natDegree_geomPoly K (by omega), Nat.add_sub_cancel]
  have hmap : (bandGeom ℤ j).map f = G := by
    simp [G, geomPoly, f, bandGeom, Polynomial.map_sum]
  have hpow : (B^(p^e)).natDegree = 3*p^e := by rw [natDegree_pow, hB, mul_comm]
  have hdrop : G.resultant (B^(p^e)) (2*j) (2*j+1) =
      G.resultant (B^(p^e)) (2*j) (3*p^e) := by
    have h := resultant_add_right_deg G (B^(p^e)) (2*j) (3*p^e) (2*j+1-3*p^e) hpow.le
    simpa only [Nat.add_sub_of_le hl, htop, one_pow, one_mul] using h
  have hmul : G.resultant B (2*j) 3 = (thirdValue (2*j+1) : K) := by
    have h := resultant_mul_right G X (quad3 K) (2*j) hG
    rw [natDegree_X, hQ] at h
    have hx := resultant_geomPoly_X_pow_odd K (show Odd (2*j+1) from ⟨j, rfl⟩) 1
    rw [pow_one, Nat.add_sub_cancel] at hx
    rw [show G.resultant X (2*j) 1 = 1 from hx, one_mul] at h
    refine h.trans ?_
    change _ = f ((geomPoly ℤ (2*j+1)).resultant (quad3 ℤ) (2*j+1-1) 2)
    rw [← resultant_map_map, geomPoly_map, quad3_map, Nat.add_sub_cancel]
  have hlead : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (mul_ne_zero X_ne_zero hQ0)
  have hra := resultant_pow_right (f:=G) (g:=B) (m:=2*j) (n:=p^e) hG
    (pow_ne_zero _ hlead)
  rw [hpow, hB, hmul, ZMod.pow_card_pow] at hra
  change f ((bandGeom ℤ j).resultant (bandIntegral (2*j+1) (bandLCM (2*j+1))) (2*j) (2*j+1)) = _
  rw [← resultant_map_map, hmap, show f = Int.castRingHom (ZMod p) by rfl, hred,
    resultant_C_mul_right, hdrop, hra]

/-- From a third-band seed to the actual harmonic discriminant. -/
theorem ThirdDetects.nonsquare {m p : ℕ} (h : ThirdDetects m p) (ho : m % 2 = 1) :
    ¬ IsSquare (truncatedLog (m^2)).discr := by
  obtain ⟨hp, h5, ⟨e, he, hl, hu⟩, hns⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let t := m/2
  have ht : m = 2*t+1 := by unfold t; omega
  have hj : m^2 = 2*(2*(t*(t+1)))+1 := by rw [ht]; ring
  refine from_integral hj (even_two_mul _) ?_
  rw [hj] at hl hu hns
  intro hs
  obtain ⟨c,hc,hred⟩ := third_resultant_mod h5 he hl hu
  have hh := hs.map (Int.castRingHom (ZMod p))
  simp only [Int.coe_castRingHom] at hh
  rw [hred] at hh
  obtain ⟨a,ha⟩ := hh
  apply hns
  refine ⟨a / c^(2*(t*(t+1))), ?_⟩
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc))).mpr
  rw [← pow_add, ← two_mul, mul_comm]
  exact ha

/-- A seed suffices for the full symmetric group at this degree. -/
theorem ThirdDetects.symmetric {m p : ℕ} (h : ThirdDetects m p)
    (hm : 3 ≤ m) (ho : m % 2 = 1) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) :=
  (galois_iff hm).mpr (h.nonsquare ho)

/-- The denominator-free Lucas test is sufficient, including all possible
zero cases (a prime at 11 can never satisfy its premise). -/
theorem third_of_lucas {m p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (he : 0 < e) (hl : 3*p^e ≤ m^2) (hu : m^2 < 4*p^e)
    (hns : ¬ IsSquare (11 * (6^(m^2) + 2^(m^2) - (lucas3 (m^2) : ZMod p)))) :
    ThirdDetects m p := by
  refine ⟨hp, h5, ⟨e, he, hl, hu⟩, ?_⟩
  have hh : 11 * (thirdValue (m^2) : ZMod p) =
      6^(m^2) + 2^(m^2) - (lucas3 (m^2) : ZMod p) := by
    have h := eleven_mul_resultant_geomPoly_quad3_int (show 1 ≤ m^2 by
      have : 0 < p^e := Nat.pow_pos hp.pos
      omega)
    change 11 * thirdValue (m^2) = _ at h
    have h' := congrArg (Int.castRingHom (ZMod p)) h
    simpa using h'
  rintro ⟨x, hx⟩
  apply hns
  refine ⟨11*x, ?_⟩
  rw [← hh, hx]; ring

/-- The integral numerator of the power difference of the roots of
`X² + 3X + 12`, divided by their initial difference. -/
def thirdDiff : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | k + 2 => -3 * thirdDiff (k + 1) - 12 * thirdDiff k

theorem thirdDiff_ne_zero {b : ℕ} (hb : 0 < b) : thirdDiff b ≠ 0 := by
  have ho : ∀ k : ℕ, thirdDiff (k+1) % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ j h =>
      rw [thirdDiff]
      omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  intro hz
  have hh := ho k
  rw [hz] at hh
  contradiction

theorem thirdDiff_height (b : ℕ) : (thirdDiff b).natAbs ≤ 6^b := by
  induction b using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j h h' =>
    rw [thirdDiff]
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_mul]
    change 3 * _ + 12 * _ ≤ _
    rw [pow_succ] at h'
    rw [pow_succ, pow_succ]
    omega

section roots
variable {F : Type*} [Field F] {A B : F}

private theorem recurrence (hs : A+B = -3) (hm : A*B = 12) (j : ℕ) :
    A^(j+2) = -3*A^(j+1) - 12*A^j := by
  rw [← hs, ← hm, pow_succ, pow_succ]
  ring

theorem third_trace (hs : A+B = -3) (hm : A*B = 12) (j : ℕ) :
    (lucas3 j : F) = A^j + B^j ∧
    (thirdDiff j : F) * (A-B) = A^j - B^j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [lucas3, thirdDiff]
  | one => simp [lucas3, thirdDiff, hs]
  | more j h h' =>
    rw [recurrence hs hm, recurrence (add_comm A B ▸ hs) (mul_comm A B ▸ hm)]
    rw [lucas3, thirdDiff]
    push_cast
    constructor
    · rw [h.1, h'.1]
      ring
    · rw [sub_mul, mul_assoc, mul_assoc (12 : F), h.2, h'.2]
      ring

/-- A coefficient identity valid in the splitting field before any
division, with no constraint on the characteristic. -/
theorem third_factor {n : ℕ} (hn : 0 < n) (hs : A+B = -3) (hm : A*B = 12) :
    (11 : F) * (thirdValue n : F) * 2^n = (A^n-2^n)*(B^n-2^n) := by
  have hh := eleven_mul_resultant_geomPoly_quad3_int hn
  change 11 * thirdValue n = _ at hh
  have hc : 11 * (thirdValue n : F) = 6^n + 2^n - (lucas3 n : F) := by
    simpa using congrArg (Int.castRingHom F) hh
  rw [hc, (third_trace hs hm n).1]
  have h12 : A^n * B^n = (6:F)^n * 2^n := by
    rw [← mul_pow, ← mul_pow, hm]
    norm_num
  linear_combination -h12

private theorem gcd_opposite {a b n p : ℕ} (hn : Odd n) (hp : 1 ≤ p)
    (ha : a ∣ n) (hap : a ∣ p-1) (hbp : b ∣ p+1) : a.Coprime b := by
  have hg : a.gcd b ∣ 2 := by
    have hg' := Nat.dvd_sub ((Nat.gcd_dvd_right a b).trans hbp)
      ((Nat.gcd_dvd_left a b).trans hap)
    rwa [show p+1-(p-1) = 2 by omega] at hg'
  have hgn := (Nat.gcd_dvd_left a b).trans ha
  have h := Nat.dvd_gcd hgn hg
  rw [(Nat.coprime_two_right.mpr hn).gcd_eq_one, Nat.dvd_one] at h
  exact h

/-- The arithmetic core of the inert zero count. The two orders are
coprime divisors of `n`, give opposite congruences on `p`, and force
two independent small integral multiples of `p`. -/
theorem third_inert_zero {n p : ℕ} [CharP F p] (hp : 1 < p) (hn : Odd n)
    (hs : A+B = -3) (hm : A*B = 12)
    (hA : A^p = B) (hB : B^p = A) (hAB : A ≠ B) (h2 : (2 : F) ≠ 0)
    (hz : (thirdValue n : F) = 0) :
    let a := orderOf (3 : F)
    let b := orderOf (A/B)
    a ∣ p-1 ∧ b ∣ p+1 ∧ a.Coprime b ∧ a*b ∣ n ∧
      (p : ℤ) ∣ 3^a - 1 ∧ (p : ℤ) ∣ thirdDiff b := by
  intro a b
  have hnp : 0 < n := hn.pos
  have hf := third_factor hnp hs hm
  rw [hz, mul_zero, zero_mul] at hf
  have htwo : (2:F)^p = 2 := by
    have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le F p hp⟩
    rw [show (2:F) = 1+1 by ring, add_pow_char _ _ p, one_pow]
  have hns : A^n = (2:F)^n ∧ B^n = (2:F)^n := by
    rcases mul_eq_zero.mp hf.symm with ha | hb
    · have h := sub_eq_zero.mp ha
      refine ⟨h, ?_⟩
      rw [← hA, ← pow_mul, Nat.mul_comm p n, pow_mul, h, ← pow_mul, Nat.mul_comm n p,
        pow_mul, htwo]
    · have h := sub_eq_zero.mp hb
      refine ⟨?_, h⟩
      rw [← hB, ← pow_mul, Nat.mul_comm p n, pow_mul, h, ← pow_mul, Nat.mul_comm n p,
        pow_mul, htwo]
  have hA0 : A ≠ 0 := fun h => by
    have hh := hns.1
    rw [h, zero_pow hnp.ne'] at hh
    exact pow_ne_zero n h2 hh.symm
  have hB0 : B ≠ 0 := fun h => by
    have hh := hns.2
    rw [h, zero_pow hnp.ne'] at hh
    exact pow_ne_zero n h2 hh.symm
  have ha : a ∣ n := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply mul_right_cancel₀ (pow_ne_zero n (mul_ne_zero h2 h2))
    rw [← mul_pow, show (3:F)*(2*2) = A*B by rw [hm]; ring, mul_pow, hns.1, hns.2,
      mul_pow, one_mul]
  have hb : b ∣ n := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [div_pow, hns.1, hns.2, div_self (pow_ne_zero _ h2)]
  have ha3 : (3:F) ≠ 0 := by
    have h : (3:F)^n = 1 := orderOf_dvd_iff_pow_eq_one.mp ha
    intro h0
    rw [h0, zero_pow hnp.ne'] at h
    exact zero_ne_one h
  have hap : a ∣ p-1 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply mul_right_cancel₀ ha3
    rw [← pow_succ, Nat.sub_add_cancel hp.le, one_mul]
    have : Fact p.Prime := ⟨CharP.char_is_prime_of_two_le F p hp⟩
    rw [show (3:F) = 2+1 by ring, add_pow_char _ _ p, htwo, one_pow]
  have hbp : b ∣ p+1 := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_succ, div_pow, hA, hB, div_mul_div_comm, mul_comm B A,
      div_self (mul_ne_zero hA0 hB0)]
  have hc := gcd_opposite hn hp.le ha hap hbp
  refine ⟨hap,hbp,hc,hc.mul_dvd_of_dvd_of_dvd ha hb, ?_, ?_⟩
  · apply (CharP.intCast_eq_zero_iff F p _).mp
    push_cast
    exact sub_eq_zero.mpr (pow_orderOf_eq_one (3:F))
  · apply (CharP.intCast_eq_zero_iff F p _).mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr hAB)
    rw [zero_mul, (third_trace hs hm b).2]
    have h : (A/B)^b = 1 := pow_orderOf_eq_one _
    rw [div_pow, div_eq_iff (pow_ne_zero _ hB0), one_mul] at h
    exact sub_eq_zero.mpr h

end roots

/-- An inert quadratic pair in characteristic `p`. The roots are for the
integral quadratic `X² + 3X + 12`, so are twice the roots of `quad3`. -/
def ThirdInert (p : ℕ) : Prop :=
  p.Prime ∧ 13 < p ∧
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (A B : F),
      A+B = -3 ∧ A*B = 12 ∧ A^p = B ∧ B^p = A ∧ A ≠ B

private theorem inert_orders {p n : ℕ} (hi : ThirdInert p) (hn : Odd n)
    (hz : (p:ℤ) ∣ thirdValue n) :
    ∃ a ∈ n.divisors, ∃ b ∈ n.divisors, a ∣ p-1 ∧ b ∣ p+1 ∧
      (p:ℤ) ∣ 3^a-1 ∧ (p:ℤ) ∣ thirdDiff b := by
  obtain ⟨hp,h13,F,_,_,A,B,hs,hm,hA,hB,hAB⟩ := hi
  have h2 : (2:F) ≠ 0 := by
    change ((2:ℕ):F) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  obtain ⟨hap,hbp,_,hab,hc,hd⟩ :=
    third_inert_zero hp.one_lt hn hs hm hA hB hAB h2
      ((CharP.intCast_eq_zero_iff F p _).mpr hz)
  exact ⟨_, Nat.mem_divisors.mpr ⟨dvd_of_mul_right_dvd hab, hn.pos.ne'⟩,
    _, Nat.mem_divisors.mpr ⟨dvd_of_mul_left_dvd hab, hn.pos.ne'⟩, hap,hbp,hc,hd⟩

private theorem height_count {S : Finset ℕ} {k j : ℕ} {z : ℤ} (hz : z ≠ 0)
    (hheight : z.natAbs ≤ 6^j) (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, 6^k ≤ p) (hd : ∀ p ∈ S, (p:ℤ) ∣ z) :
    k*S.card ≤ j := by
  have hprod : (∏ p ∈ S, (p:ℤ)) ∣ z := by
    apply Finset.prod_dvd_of_coprime _ hd
    intro p hp' q hq' hne
    exact ((Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne).isCoprime
  have hdvd : (∏ p ∈ S, p) ∣ z.natAbs := by
    rw [← Int.natCast_dvd, Nat.cast_prod]
    exact hprod
  refine (Nat.pow_le_pow_iff_right (by decide : 1 < 6)).mp ?_
  rw [pow_mul, ← Finset.prod_const]
  exact (Finset.prod_le_prod hlo).trans
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd).trans hheight)

private theorem progression_count {S : Finset ℕ} {d L H : ℕ} (hd : 0 < d)
    (hlo : ∀ p ∈ S, L ≤ p) (hhi : ∀ p ∈ S, p ≤ L+H)
    (hstep : ∀ p ∈ S, ∀ r ∈ S, p < r → d ∣ r-p) :
    (S.card-1) * d ≤ H := by
  let f (p : ℕ) := (p-L)/d
  have hlt (p) (hp : p ∈ S) (r) (hr : r ∈ S) (hpr : p < r) : f p < f r := by
    have hadd := Nat.le_of_dvd (show 0 < r-p by omega) (hstep p hp r hr hpr)
    have hl := hlo p hp
    have hdiv := Nat.div_mul_le_self (p-L) d
    unfold f
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.succ_mul]
    omega
  have hc : S.card ≤ (Finset.range (H/d+1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by have := hhi p hp; omega))
    intro p hp r hr he
    rcases lt_trichotomy p r with h | h | h
    · exact ((hlt p hp r hr h).ne he).elim
    · exact h
    · exact ((hlt r hr p hp h).ne he.symm).elim
  rw [Finset.card_range] at hc
  exact (Nat.le_div_iff_mul_le hd).mp (Nat.sub_le_iff_le_add.mpr hc)

/-- In a length-H interval each inert zero fibre at fixed orders has
at most 1 + (H/(2k²))^(1/3) primes, where all primes are at least 6^k.
The factor 2 records that differences of the primes are even. -/
theorem third_order_fibre {S : Finset ℕ} {a b n k L H : ℕ} (hn : Odd n)
    (ha : a ∣ n) (hb : b ∣ n)
    (hp : ∀ p ∈ S, p.Prime) (h5 : ∀ p ∈ S, 5 ≤ p)
    (h6 : ∀ p ∈ S, 6^k ≤ p) (hlo : ∀ p ∈ S, L ≤ p) (hhi : ∀ p ∈ S, p ≤ L+H)
    (hh : ∀ p ∈ S, a ∣ p-1 ∧ b ∣ p+1 ∧ (p:ℤ) ∣ 3^a-1 ∧ (p:ℤ) ∣ thirdDiff b) :
    2*k^2*(S.card-1)^3 ≤ H := by
  have ha0 := Nat.pos_of_dvd_of_pos ha hn.pos
  have hb0 := Nat.pos_of_dvd_of_pos hb hn.pos
  have h3 : 0 < (3:ℤ)^a - 1 := sub_pos.mpr (one_lt_pow₀ (by decide) ha0.ne')
  have h3' : ((3:ℤ)^a-1).natAbs ≤ 6^a := by
    have hs : (3:ℤ)^a-1 ≤ (6:ℤ)^a := by
      have hh' := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 3) (by decide : (3:ℤ) ≤ 6) a
      omega
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_of_pos h3]
    exact_mod_cast hs
  have hca := height_count h3.ne' h3' hp h6 fun p h => (hh p h).2.2.1
  have hcb := height_count (thirdDiff_ne_zero hb0) (thirdDiff_height b) hp h6
    fun p h => (hh p h).2.2.2
  have hprog : (S.card-1)*(2*(a*b)) ≤ H := by
    apply progression_count (by positivity) hlo hhi
    intro p h r h' hpr
    have hpl := h5 p h
    have hp2 := Nat.odd_iff.mp ((hp p h).odd_of_ne_two (by omega))
    have hr2 := Nat.odd_iff.mp ((hp r h').odd_of_ne_two (by omega))
    obtain ⟨hap,hbp,_⟩ := hh p h
    obtain ⟨har,hbr,_⟩ := hh r h'
    have hc := gcd_opposite hn (by omega) ha hap hbp
    have hab := hc.mul_dvd_of_dvd_of_dvd ha hb
    have htwo := Nat.Coprime.of_dvd (dvd_refl 2) hab (Nat.coprime_two_left.mpr hn)
    apply htwo.mul_dvd_of_dvd_of_dvd (by omega)
    apply hc.mul_dvd_of_dvd_of_dvd
    · have hh' := Nat.dvd_sub har hap
      rwa [show r-1-(p-1) = r-p by omega] at hh'
    · have hh' := Nat.dvd_sub hbr hbp
      rwa [show r+1-(p+1) = r-p by omega] at hh'
  have hk : k*(S.card-1) ≤ k*S.card := Nat.mul_le_mul_left k (by omega)
  calc
    _ = (S.card-1)*(2*((k*(S.card-1))*(k*(S.card-1)))) := by ring
    _ ≤ (S.card-1)*(2*(a*b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (hk.trans hca) (hk.trans hcb)))
    _ ≤ H := hprog

/-- A uniform short-interval bound for the *actual* inert zeros. There is
no estimate for the split zeros in this assertion. -/
theorem third_inert_count {n k L H t : ℕ} (hn : Odd n) (S : Finset ℕ)
    (h6 : ∀ p ∈ S, 6^k ≤ p) (hlo : ∀ p ∈ S, L ≤ p) (hhi : ∀ p ∈ S, p ≤ L+H)
    (hi : ∀ p ∈ S, ThirdInert p) (hz : ∀ p ∈ S, (p:ℤ) ∣ thirdValue n)
    (ht : H < 2*k^2*t^3) : S.card ≤ n.divisors.card^2 * t := by
  let U (a b : ℕ) := S.filter (fun p => a ∣ p-1 ∧ b ∣ p+1 ∧
    (p:ℤ) ∣ 3^a-1 ∧ (p:ℤ) ∣ thirdDiff b)
  have hsub : S ⊆ n.divisors.biUnion (fun a => n.divisors.biUnion (U a)) := by
    intro p h
    obtain ⟨a,ha,b,hb,hc⟩ := inert_orders (hi p h) hn (hz p h)
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_biUnion.mpr
      ⟨b,hb,Finset.mem_filter.mpr ⟨h,hc⟩⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [pow_two, mul_assoc]
  apply Finset.card_biUnion_le_card_mul
  intro a ha
  apply Finset.card_biUnion_le_card_mul
  intro b hb
  have hsu : U a b ⊆ S := Finset.filter_subset _ _
  have hpr (p) (h : p ∈ U a b) := hi p (hsu h)
  have hh := third_order_fibre (S := U a b) hn (Nat.mem_divisors.mp ha).1
    (Nat.mem_divisors.mp hb).1 (fun p h => (hpr p h).1)
    (fun p h => by have := (hpr p h).2.1; omega)
    (fun p h => h6 p (hsu h)) (fun p h => hlo p (hsu h))
    (fun p h => hhi p (hsu h)) (fun _ h => (Finset.mem_filter.mp h).2)
  by_contra! hlt
  exact ht.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show t ≤ (U a b).card-1 by omega) 3)).trans hh)

section norm

variable {F : Type*} [Field F]

private def traceRec (t : F) : ℕ → F
  | 0 => 2
  | 1 => t
  | j + 2 => t * traceRec t (j+1) - traceRec t j

private def chord (t : F) : ℕ → F
  | 0 => 1
  | 1 => t+1
  | j + 2 => t * chord t (j+1) - chord t j

private theorem chord_invariant (t : F) (j : ℕ) :
    chord t (j+1)^2 + chord t j ^ 2 - t*chord t (j+1)*chord t j = t+2 := by
  induction j with
  | zero => rw [chord, chord]; ring
  | succ j ih =>
    rw [chord]
    linear_combination ih

private theorem trace_chord (t : F) (j : ℕ) :
    traceRec t (2*j+1) = 2 - (2-t)*(chord t j)^2 ∧
    traceRec t (2*j+2) = t - (2-t)*chord t j*chord t (j+1) := by
  induction j with
  | zero =>
    norm_num [traceRec, chord]
    ring
  | succ j ih =>
    have h : traceRec t (2*j+1+2) = 2-(2-t)*chord t (j+1)^2 := by
      rw [traceRec, ih.2, ih.1]
      linear_combination (2-t) * chord_invariant t j
    rw [show 2*(j+1) = 2*j+2 by omega]
    refine ⟨h, ?_⟩
    rw [traceRec, show 2*j+2+1 = 2*j+1+2 by omega, h, ih.2, chord]
    ring

private theorem scale_trace {s t : F} (h12 : s^2 = 12) (h3 : s*t = -3) (j : ℕ) :
    (lucas3 j : F) = s^j * traceRec t j := by
  induction j using Nat.twoStepInduction with
  | zero => norm_num [lucas3, traceRec]
  | one => simpa only [lucas3, Int.cast_neg, Int.cast_ofNat, pow_one, traceRec] using h3.symm
  | more j ih ih' =>
    rw [lucas3, traceRec]
    push_cast
    rw [ih, ih', ← h12, ← h3, pow_succ, pow_succ]
    ring

/-- Norm-one specialization of the third-band character (#215).
The formula includes the potentially vanishing square factor. -/
theorem third_norm_formula {j : ℕ} {u : F} (hu : u^2 = 3)
    (hun : u^(2*j+1) = 1) (h2 : (2:F) ≠ 0) :
    ∃ y : F, 11*u*(thirdValue (2*j+1) : F) = (4*u+3)*y^2 := by
  let t := -3 / (2*u)
  have hu0 : u ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega)] at hun
    exact zero_ne_one hun
  have h12 : (2*u)^2 = 12 := by rw [mul_pow, hu]; ring
  have h3 : (2*u)*t = -3 := by
    unfold t
    rw [mul_div_cancel₀ _ (mul_ne_zero h2 hu0)]
  have hn : (3:F)^(2*j+1) = 1 := by
    rw [← hu, ← pow_mul, Nat.mul_comm 2, pow_mul, hun, one_pow]
  have h6 : (6:F)^(2*j+1) = 2^(2*j+1) := by
    rw [show (6:F) = 2*3 by ring, mul_pow, hn, mul_one]
  have hh := eleven_mul_resultant_geomPoly_quad3_int (show 1 ≤ 2*j+1 by omega)
  change 11 * thirdValue (2*j+1) = _ at hh
  have hc : 11 * (thirdValue (2*j+1) : F) =
      6^(2*j+1)+2^(2*j+1)-(lucas3 (2*j+1):F) := by
    simpa using congrArg (Int.castRingHom F) hh
  refine ⟨2^j * chord t j, ?_⟩
  rw [h6, scale_trace h12 h3, (trace_chord t j).1, mul_pow, hun, mul_one,
    pow_succ, pow_mul', pow_two] at hc
  rw [mul_comm 11 u, mul_assoc, hc]
  linear_combination -(2^j)^2 * (chord t j)^2 * h3

end norm

/-- The negative-sign norm candidate contains no information about
the order of the ratio. Its zero cases must be removed separately. -/
def ThirdNormCandidate (n p : ℕ) : Prop :=
  (3:ZMod p)^n = 1 ∧ ¬ IsSquare (11 * (4 * (3:ZMod p)^(n/2+1) + 3))

theorem third_norm_seed {m p e : ℕ} (hp : p.Prime) (h13 : 13 < p)
    (ho : m % 2 = 1) (he : 0 < e) (hl : 3*p^e ≤ m^2) (hu : m^2 < 4*p^e)
    (h : ThirdNormCandidate (m^2) p) (hz : ¬ (p:ℤ) ∣ thirdValue (m^2)) :
    ThirdDetects m p := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := digit_ne_zero (by omega) 2 (by decide) (by decide)
  have h11 : (11:ZMod p) ≠ 0 := by
    change ((11:ℕ):ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  refine ⟨hp, by omega, ⟨e,he,hl,hu⟩, ?_⟩
  obtain ⟨hn,hns⟩ := h
  obtain ⟨j, hj⟩ := (Nat.odd_iff.mpr ho).pow (n:=2)
  rw [hj] at hz hn hns ⊢
  rw [show (2*j+1)/2 = j by omega] at hns
  let u := (3:ZMod p)^(j+1)
  have hu2 : u^2 = 3 := by
    unfold u
    rw [← pow_mul, show (j+1)*2=2*j+1+1 by omega, pow_succ, hn, one_mul]
  have hun : u^(2*j+1) = 1 := by
    unfold u
    rw [← pow_mul, Nat.mul_comm, pow_mul, hn, one_pow]
  have hus : IsSquare u := by
    refine ⟨u^(j+1), ?_⟩
    rw [← pow_add, show j+1+(j+1)=2*j+1+1 by omega, pow_succ, hun, one_mul]
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hun
    exact zero_ne_one hun
  obtain ⟨y,hy⟩ := third_norm_formula hu2 hun h2
  have hR : (thirdValue (2*j+1) : ZMod p) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hy2 : y^2 ≠ 0 := by
    intro h0
    rw [h0,mul_zero] at hy
    exact mul_ne_zero (mul_ne_zero h11 hu0) hR hy
  intro hs
  apply hns
  change IsSquare (11*(4*u+3))
  have hh : (11:ZMod p)*(4*u+3) =
      (11^2 * u * (thirdValue (2*j+1) : ZMod p))/y^2 := by
    apply (eq_div_iff hy2).mpr
    rw [mul_assoc, ← hy]
    ring
  rw [hh]
  exact (((IsSquare.sq _).mul hus).mul hs).div (IsSquare.sq _)

/-- A pointwise test on the *prescribed* root. Only candidates in the
actual exponent-one third band enter. Their norm sign is computed with
a single rational modular exponent, not with the auxiliary resultant.
No existence or lower bound for such a set is assumed elsewhere. -/
theorem third_norm_window {m k L H t : ℕ} (ho : m % 2 = 1) (S : Finset ℕ)
    (h6 : ∀ p ∈ S, 6^k ≤ p) (hlo : ∀ p ∈ S, L ≤ p) (hhi : ∀ p ∈ S, p ≤ L+H)
    (hband : ∀ p ∈ S, 3*p ≤ m^2 ∧ m^2 < 4*p)
    (hi : ∀ p ∈ S, ThirdInert p) (hc : ∀ p ∈ S, ThirdNormCandidate (m^2) p)
    (ht : H < 2*k^2*t^3) (hsize : (m^2).divisors.card^2*t < S.card) :
    ∃ p ∈ S, ThirdDetects m p := by
  by_contra! hno
  have hz (p) (h : p ∈ S) : (p:ℤ) ∣ thirdValue (m^2) := by
    by_contra hz
    exact hno p h (third_norm_seed (hi p h).1 (hi p h).2.1 ho
      (e:=1) (by decide) (by rw [pow_one]; exact (hband p h).1)
      (by rw [pow_one]; exact (hband p h).2) (hc p h) hz)
  exact hsize.not_ge (third_inert_count (Nat.odd_iff.mpr ho).pow S h6 hlo hhi hi hz ht)

/-- For an individual inert candidate the gcd of the degree with
`p+1` alone can exclude the zero. In particular the test does not need
the Lucas value or the factorization of either norm. -/
theorem third_norm_gcd {m p : ℕ} (ho : m % 2 = 1)
    (hband : 3*p ≤ m^2 ∧ m^2 < 4*p)
    (hi : ThirdInert p) (hc : ThirdNormCandidate (m^2) p)
    (hg : 6^((m^2).gcd (p+1)) < p) :
    ThirdDetects m p := by
  apply third_norm_seed hi.1 hi.2.1 ho (e:=1) (by decide)
    (by rw [pow_one]; exact hband.1) (by rw [pow_one]; exact hband.2) hc
  intro hz
  have hn : Odd (m^2) := (Nat.odd_iff.mpr ho).pow
  obtain ⟨_,_,b,hb,_,hbp,_,hd⟩ := inert_orders hi hn hz
  have hbn := (Nat.mem_divisors.mp hb).1
  have hpos := Nat.pos_of_dvd_of_pos hbn hn.pos
  have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos
    (Nat.gcd_dvd_left (m^2) (p+1)) hn.pos) (Nat.dvd_gcd hbn hbp)
  have hbound := Nat.le_of_dvd (Int.natAbs_pos.mpr (thirdDiff_ne_zero hpos))
    (Int.natCast_dvd.mp hd)
  exact hg.not_ge ((hbound.trans (thirdDiff_height b)).trans (Nat.pow_le_pow_right (by decide : 0 < 6) hle))

end Yamamura.Research.OddSquare
