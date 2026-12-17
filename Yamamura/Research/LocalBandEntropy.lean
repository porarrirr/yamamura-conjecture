module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conditional concentration of second-band signs on short progressions -/

public section
namespace Yamamura.Research.LocalBandEntropy

open Finset Real

/-- Linear test for the change of the log score at one label.
The reference mass must be positive only on the observed support. -/
private theorem log_test {p q f t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) (hf : |f| ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    t * ((p - q) * f) - 2*t^2*p + p - q ≤ p * log p - p * log q := by
  have htf : |t*f| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht hf)
  obtain ⟨ha, hb⟩ := abs_le.mp htf
  have hpos : 0 < 1 + t*f := by linarith
  have hsq : (t*f)^2 ≤ t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ t+t*f by linarith)]
  have hlo : t*f - 2*t^2 ≤ log (1+t*f) := by
    have h := one_sub_inv_le_log_of_pos hpos
    have hx : (1+t*f)⁻¹ ≤ 1-(t*f - 2*t^2) := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*(t*f) by linarith)]
    linarith
  rcases hp.eq_or_lt with h | h
  · subst p
    linarith [mul_nonneg hq hpos.le]
  have hq' := hs h
  have hu' := log_le_sub_one_of_pos (div_pos (mul_pos hq' hpos) h)
  rw [log_div (mul_pos hq' hpos).ne' h.ne', log_mul hq'.ne' hpos.ne'] at hu'
  have h' := mul_le_mul_of_nonneg_right hu' hp
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at h'
  linarith [mul_le_mul_of_nonneg_left hlo hp]

/-- A bounded signed statistic under two distributions. The right side
is their relative entropy. No positive lower bound on a mass is needed. -/
theorem tilted {ι : Type*} (I : Finset ι) (p q f : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hq : ∀ i ∈ I, 0 ≤ q i)
    (hs : ∀ i ∈ I, 0 < p i → 0 < q i)
    (hP : ∑ i ∈ I, p i = 1) (hQ : ∑ i ∈ I, q i = 1)
    (hf : ∀ i ∈ I, |f i| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    t * (∑ i ∈ I, (p i - q i) * f i) - 2*t^2 ≤
      (∑ i ∈ I, p i * log (p i)) - ∑ i ∈ I, p i * log (q i) := by
  have h := sum_le_sum (s := I) fun i hi =>
    log_test (hp i hi) (hq i hi) (hs i hi) (hf i hi) ht hu
  simpa only [sum_sub_distrib, sum_add_distrib, ← mul_sum, hP, hQ, mul_one,
    add_sub_cancel_right] using h

/-- The log score is minus the Shannon entropy, in nats. -/
noncomputable def score {ι : Type*} (I : Finset ι) (p : ι → ℝ) : ℝ :=
  ∑ i ∈ I, p i * log (p i)

/-- The average collision probability bounds the score from above. -/
theorem of_collision {ι : Type*} (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hP : ∑ i ∈ I, p i = 1)
    {b : ℝ} (hb : 0 < b) (hc : ∑ i ∈ I, (p i)^2 ≤ b) :
    score I p ≤ log b := by
  have h : ∀ i ∈ I, p i * log (p i) - p i * log b ≤ (p i)^2 / b - p i := by
    intro i hi
    rcases (hp i hi).eq_or_lt with h | h
    · rw [← h]
      simp
    have hv := log_le_sub_one_of_pos (div_pos h hb)
    rw [log_div h.ne' hb.ne'] at hv
    convert mul_le_mul_of_nonneg_left hv h.le using 1 <;> ring
  have hh := sum_le_sum h
  simp only [sum_sub_distrib, div_eq_mul_inv, ← sum_mul, hP, one_mul] at hh
  rw [← div_eq_mul_inv] at hh
  unfold score
  linarith [(div_le_one hb).mpr hc]

/-- Relative entropy averaged over a partition is the change in score. -/
theorem increment {ι κ : Type*} (I : Finset ι) (X : Finset κ) (w : κ → ℝ)
    (p : κ → ι → ℝ) (q : ι → ℝ) (f : κ → ι → ℝ)
    (hw : ∀ x ∈ X, 0 < w x) (hW : ∑ x ∈ X, w x = 1)
    (hp : ∀ x ∈ X, ∀ i ∈ I, 0 ≤ p x i)
    (hP : ∀ x ∈ X, ∑ i ∈ I, p x i = 1)
    (hmix : ∀ i ∈ I, ∑ x ∈ X, w x * p x i = q i)
    (hf : ∀ x ∈ X, ∀ i ∈ I, |f x i| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    t * (∑ x ∈ X, w x * ∑ i ∈ I, (p x i - q i) * f x i) - 2*t^2 ≤
      ∑ x ∈ X, w x * (score I (p x) - score I q) := by
  have hpos (i) (hi : i ∈ I) (x) (hx : x ∈ X) : 0 ≤ w x * p x i :=
    mul_nonneg (hw x hx).le (hp x hx i hi)
  have hq (i) (hi : i ∈ I) : 0 ≤ q i := by
    rw [← hmix i hi]
    exact sum_nonneg (hpos i hi)
  have hs (x) (hx : x ∈ X) (i) (hi : i ∈ I) (hp' : 0 < p x i) : 0 < q i := by
    rw [← hmix i hi]
    exact (mul_pos (hw x hx) hp').trans_le (single_le_sum (hpos i hi) hx)
  have hQ : ∑ i ∈ I, q i = 1 := by
    calc
      _ = ∑ i ∈ I, ∑ x ∈ X, w x * p x i := sum_congr rfl fun i hi => (hmix i hi).symm
      _ = ∑ x ∈ X, w x := by
        rw [sum_comm]
        exact sum_congr rfl fun x hx => by rw [← mul_sum, hP x hx, mul_one]
      _ = 1 := hW
  have hcross : (∑ x ∈ X, w x * ∑ i ∈ I, p x i * log (q i)) = score I q := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl fun i hi => by rw [← sum_mul, hmix i hi]
  have h := sum_le_sum (s := X) fun x hx =>
    mul_le_mul_of_nonneg_left
      (tilted I (p x) q (f x) (hp x hx) hq (hs x hx) (hP x hx) hQ (hf x hx) ht hu)
      (hw x hx).le
  simp only [mul_sub, sum_sub_distrib] at h ⊢
  rw [hcross, ← sum_mul, hW, one_mul] at h
  rw [← sum_mul, hW, one_mul]
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum]
  exact congrArg (· - 2*t^2) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

/-- A bias separating the joint law from the independent one yields a
single conditioning label that keeps mass and raises the column score. -/
theorem select {ι κ : Type*} (I : Finset ι) (X : Finset κ) (w : κ → ℝ)
    (p : κ → ι → ℝ) (q : ι → ℝ) (f : κ → ι → ℝ)
    (hw : ∀ x ∈ X, 0 < w x) (hW : ∑ x ∈ X, w x = 1)
    (hp : ∀ x ∈ X, ∀ i ∈ I, 0 ≤ p x i)
    (hP : ∀ x ∈ X, ∑ i ∈ I, p x i = 1)
    (hmix : ∀ i ∈ I, ∑ x ∈ X, w x * p x i = q i)
    (hf : ∀ x ∈ X, ∀ i ∈ I, |f x i| ≤ 1)
    {t b : ℝ} (ht : 0 < t) (hu : t ≤ 1/2)
    (hb : ∀ x ∈ X, score I (p x) - score I q ≤ b)
    (hbias : 5*t ≤ ∑ x ∈ X, w x * ∑ i ∈ I, (p x i - q i) * f x i) :
    ∃ x ∈ X, t^2 ≤ w x * b * X.card ∧ score I q + t^2 ≤ score I (p x) := by
  have h := increment I X w p q f hw hW hp hP hmix hf ht.le hu
  have hne : X.Nonempty := by
    by_contra! hn
    simp [hn] at hW
  have hn : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr hne
  by_contra! hbad
  have ha (x) (hx : x ∈ X) :
      w x * (score I (p x) - score I q) ≤ w x * t^2 + t^2 / X.card := by
    by_cases hsmall : w x * b * X.card < t^2
    · exact (mul_le_mul_of_nonneg_left (hb x hx) (hw x hx).le).trans
        (((le_div_iff₀ hn).mpr hsmall.le).trans (le_add_of_nonneg_left
          (mul_nonneg (hw x hx).le (sq_nonneg _))))
    have hgain := hbad x hx (le_of_not_gt hsmall)
    exact (mul_le_mul_of_nonneg_left (by linarith : score I (p x) - score I q ≤ t^2)
      (hw x hx).le).trans (le_add_of_nonneg_right (by positivity))
  have hh := sum_le_sum ha
  rw [sum_add_distrib, ← sum_mul, hW, one_mul, sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ hn.ne'] at hh
  nlinarith [mul_le_mul_of_nonneg_left hbias ht.le]

/-- A separating row of the sign table on a set E of indices. X lists
its occupied labels and F gives the corresponding subsets. The letter
I indexes all pairs (column, possible residue). -/
def Separates {ι : Type*} (I : Finset ι) (law : Finset ℕ → ι → ℝ)
    (E : Finset ℕ) (t M : ℝ) : Prop :=
  ∃ (X : Finset ℕ) (F : ℕ → Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ι → ℝ) (b : ℝ),
    (∀ x ∈ X, F x ⊆ E) ∧
    (∀ x ∈ X, (F x).card = w x * (E.card : ℝ)) ∧
    (∀ x ∈ X, 0 < w x) ∧ (∑ x ∈ X, w x = 1) ∧
    (∀ x ∈ X, ∀ i ∈ I, 0 ≤ law (F x) i) ∧
    (∀ x ∈ X, ∑ i ∈ I, law (F x) i = 1) ∧
    (∀ i ∈ I, ∑ x ∈ X, w x * law (F x) i = law E i) ∧
    (∀ x ∈ X, ∀ i ∈ I, |f x i| ≤ 1) ∧
    (∀ x ∈ X, score I (law (F x)) - score I (law E) ≤ b) ∧
    b * X.card ≤ M * t^2 ∧
    5*t ≤ ∑ x ∈ X, w x * ∑ i ∈ I, (law (F x) i - law E i) * f x i

/-- Finite exceptional-set bound. Only subsets at or above the threshold
A need the collision and separation estimates. The row, its partition,
and its signed test may change at every stage. -/
theorem exception_bound {ι : Type*} (I : Finset ι) (law : Finset ℕ → ι → ℝ)
    (T : Finset ℕ) {A M t u : ℝ} (hA : 0 < A) (hM : 1 ≤ M)
    (ht : 0 < t) (hu : t ≤ 1/2) (hpos : 0 < u)
    (hlaw : ∀ E ⊆ T, A ≤ (E.card : ℝ) →
      (∀ i ∈ I, 0 ≤ law E i) ∧ (∑ i ∈ I, law E i = 1) ∧
      (∑ i ∈ I, (law E i)^2 ≤ u) ∧ Separates I law E t M)
    (k : ℕ) (hstop : log u < score I (law T) + k * t^2) :
    (T.card : ℝ) < A * M^k := by
  have hm : 0 < M := by linarith
  have claim (j : ℕ) (E : Finset ℕ) (hE : E ⊆ T)
      (he : A * M^j ≤ (E.card : ℝ)) : score I (law E) + j * t^2 ≤ log u := by
    induction j generalizing E with
    | zero =>
      rw [pow_zero, mul_one] at he
      obtain ⟨h₁, h₂, h₃, _⟩ := hlaw E hE he
      simpa using of_collision I (law E) h₁ h₂ hpos h₃
    | succ j ih =>
      have he' : A ≤ (E.card : ℝ) := (le_mul_of_one_le_right hA.le
        (one_le_pow₀ hM)).trans he
      obtain ⟨_, _, _, X, F, w, f, b, hsub, hsize, hw, hW, hp, hP, hmix, hf,
        hb, hcost, hbias⟩ := hlaw E hE he'
      obtain ⟨x, hx, hmass, hg⟩ :=
        select I X w (fun z => law (F z)) (law E) f hw hW hp hP hmix hf ht hu hb hbias
      have hfrac : 1 ≤ w x * M := by
        apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)).mp
        rw [one_mul]
        rw [mul_assoc] at hmass
        exact (hmass.trans (mul_le_mul_of_nonneg_left hcost (hw x hx).le)).trans_eq
          (mul_assoc _ _ _).symm
      have hlarge : A * M^j ≤ ((F x).card : ℝ) := by
        rw [hsize x hx]
        rw [pow_succ, ← mul_assoc] at he
        calc
          _ ≤ A * M^j * (w x * M) := le_mul_of_one_le_right (by positivity) hfrac
          _ = w x * (A * M^j * M) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left he (hw x hx).le
      have hi := ih (F x) (Subset.trans (hsub x hx) hE) hlarge
      rw [Nat.cast_succ]
      linarith
  exact lt_of_not_ge fun h => hstop.not_ge (claim k T (Subset.refl T) h)

end Yamamura.Research.LocalBandEntropy
