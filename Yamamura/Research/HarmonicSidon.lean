module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Separation of two products on an odd cycle

The arithmetic of the cyclic indices, including repeated points, zero midpoints
and all binary wraparounds. The analytic and reduction inputs are explicit in
`sidon_of_fold`.
-/

public section
namespace Yamamura.Research.HarmonicSidon

variable {n : ℕ} [NeZero n]

/-- Distance to zero measured on the cycle. -/
def fold (x : ZMod n) : ℕ := min x.val (n - x.val)

private theorem digit_ordered (x y : ZMod n) (hxy : x.val < y.val)
    (d : ℕ) (hd : n ≤ 2 ^ d) :
    ∃ j < d, ¬ (2 * ((2 : ZMod n)^j * x).val < n ↔
      2 * ((2 : ZMod n)^j * y).val < n) := by
  by_contra bad
  have step (j : ℕ) (hj : j < d) :
      (2 * ((2 : ZMod n)^j * x).val < n ↔
        2 * ((2 : ZMod n)^j * y).val < n) := by
    exact Classical.byContradiction (fun h => bad ⟨j, hj, h⟩)
  have gap (j : ℕ) (hj : j ≤ d) :
      ((2 : ZMod n)^j * x).val + 2 ^ j ≤ ((2 : ZMod n)^j * y).val := by
    induction j with
    | zero => simpa using hxy
    | succ j ih =>
      specialize ih (by omega)
      have bit := step j hj
      rw [pow_succ' (2 : ZMod n), mul_assoc, mul_assoc, two_mul, two_mul,
        pow_succ (2 : ℕ)]
      by_cases hx : 2 * ((2 : ZMod n)^j * x).val < n
      · have hy := bit.mp hx
        rw [ZMod.val_add_of_lt (by omega), ZMod.val_add_of_lt (by omega)]
        omega
      · have hy := mt bit.mpr hx
        rw [ZMod.val_add_of_le (by omega), ZMod.val_add_of_le (by omega)]
        omega
  have := gap d le_rfl
  have := ZMod.val_lt ((2 : ZMod n)^d * y)
  omega

/-- A distinguishing binary digit occurs before the first dyadic mesh
at least as fine as the original cycle. -/
theorem separating_digit (x y : ZMod n) (h : x ≠ y) (d : ℕ) (hd : n ≤ 2 ^ d) :
    ∃ j < d, ¬ (2 * ((2 : ZMod n)^j * x).val < n ↔
      2 * ((2 : ZMod n)^j * y).val < n) := by
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun hx => h (ZMod.val_injective n hx)) with hl | hl
  · exact digit_ordered x y hl d hd
  · obtain ⟨j, hj, hv⟩ := digit_ordered y x hl d hd
    exact ⟨j, hj, fun h' => hv h'.symm⟩

private theorem add_val (a b : ZMod n) :
    (a + b).val = if a.val + b.val < n then a.val + b.val else a.val + b.val - n := by
  split
  · exact ZMod.val_add_of_lt ‹_›
  · exact ZMod.val_add_of_le (by omega)

private theorem order_at_midpoint (hn : Odd n) (u k : ZMod n) (hk : k ≠ 0) :
    ((2 * u.val < n ↔ 2 * k.val < n) →
      fold (u - k) ≤ fold (u + k) ∧ (u ≠ 0 → fold (u - k) < fold (u + k))) ∧
    (¬ (2 * u.val < n ↔ 2 * k.val < n) →
      fold (u + k) ≤ fold (u - k) ∧ (u ≠ 0 → fold (u + k) < fold (u - k))) := by
  have hv := ZMod.val_lt u
  have hw := ZMod.val_lt k
  have hw' := mt (ZMod.val_eq_zero k).mp hk
  have hpos : u ≠ 0 → 0 < u.val := fun h => Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero u).mp h)
  have ho := Nat.odd_iff.mp hn
  by_cases hzero : u = 0
  · subst u
    simp [fold, ZMod.neg_val, hk, Nat.sub_sub_self hw.le, min_comm]
  specialize hpos hzero
  unfold fold
  rw [sub_eq_add_neg, add_val, ZMod.neg_val, ite_eq_right hk, add_val]
  split_ifs <;> omega

/-- All values are positive, and their order is precisely the reverse of
folded cyclic distance. -/
def FoldProfile (f : ZMod n → ℝ) : Prop :=
  (∀ i, 0 < f i) ∧ (∀ i j, fold i ≤ fold j → f j ≤ f i) ∧
    (∀ i j, fold i < fold j → f j < f i)

omit [NeZero n] in
private theorem strict_product {f : ZMod n → ℝ} (hf : FoldProfile f)
    (u v k : ZMod n) (huv : u ≠ v)
    (hu : fold (u - k) ≤ fold (u + k) ∧ (u ≠ 0 → fold (u - k) < fold (u + k)))
    (hv : fold (v + k) ≤ fold (v - k) ∧ (v ≠ 0 → fold (v + k) < fold (v - k))) :
    f (u + k) * f (v - k) < f (u - k) * f (v + k) := by
  by_cases h : u = 0
  · have hv0 : v ≠ 0 := fun e => huv (h.trans e.symm)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hf.2.1 _ _ hu.1) (hf.1 _).le)
      (mul_lt_mul_of_pos_left (hf.2.2 _ _ (hv.2 hv0)) (hf.1 _))
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (hf.2.2 _ _ (hu.2 h)) (hf.1 _))
      (mul_le_mul_of_nonneg_left (hf.2.1 _ _ hv.1) (hf.1 _).le)

omit [NeZero n] in
private theorem two_unit (hn : Odd n) : IsUnit (2 : ZMod n) := by
  simpa using (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)

/-- The two midpoints and the common half-gap. A binary shift yields a
strict comparison whenever the two pairs are distinct. -/
theorem midpoint_separation (hn : Odd n) {f : ZMod n → ℝ} (hf : FoldProfile f)
    (u v k : ZMod n) (huv : u ≠ v) (hk : k ≠ 0) (d : ℕ) (hd : n ≤ 2 ^ d) :
    ∃ j < d, f (2 ^ j * (u + k)) * f (2 ^ j * (v - k)) ≠
      f (2 ^ j * (u - k)) * f (2 ^ j * (v + k)) := by
  obtain ⟨j, hj, sep⟩ := separating_digit u v huv d hd
  have hj' := (two_unit hn).pow j
  have hne : (2 : ZMod n)^j * u ≠ 2^j * v :=
    fun h => huv (hj'.mul_right_inj.mp h)
  have hk' : (2 : ZMod n)^j * k ≠ 0 := by
    intro h
    exact hk (hj'.mul_right_inj.mp (h.trans (mul_zero _).symm))
  have hu := order_at_midpoint hn (2^j * u) (2^j * k) hk'
  have hv := order_at_midpoint hn (2^j * v) (2^j * k) hk'
  refine ⟨j, hj, ?_⟩
  rw [mul_add, mul_sub, mul_sub, mul_add]
  by_cases h : 2 * ((2 : ZMod n)^j * u).val < n ↔ 2 * ((2 : ZMod n)^j * k).val < n
  · have h' := hv.2 (fun e => sep (h.trans e.symm))
    exact (strict_product hf _ _ _ hne (hu.1 h) h').ne
  · have h' := hv.1 (by tauto)
    simpa only [mul_comm] using
      (strict_product hf _ _ _ (Ne.symm hne) h' (hu.2 h)).ne'

/-- The binary separation argument, with the first-band sum equality
and Galois propagation supplied as explicit hypotheses. -/
theorem sidon_of_fold (hn : Odd n) {f : ZMod n → ℝ} (hf : FoldProfile f)
    (a b c d : ZMod n) (hs : a + b = c + d)
    (he : ∀ j : ℕ, f (2 ^ j * a) * f (2 ^ j * b) = f (2 ^ j * c) * f (2 ^ j * d)) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  by_cases h : a - c = 0
  · have h' := sub_eq_zero.mp h
    exact Or.inl ⟨h', add_left_cancel (h' ▸ hs : c + b = c + d)⟩
  by_cases h' : a + c = b + d
  · have hbc : b = c := (two_unit hn).mul_right_inj.mp (by linear_combination hs - h')
    exact Or.inr ⟨add_right_cancel (by rw [hs, add_comm c, hbc]), hbc⟩
  obtain ⟨j, _, hne⟩ := midpoint_separation hn hf (a + c) (b + d) (a - c) h' h n
    Nat.lt_two_pow_self.le
  have h1 : a + c + (a - c) = 2 * a := by ring
  have h2 : b + d - (a - c) = 2 * b := by linear_combination -hs
  have h3 : a + c - (a - c) = 2 * c := by ring
  have h4 : b + d + (a - c) = 2 * d := by linear_combination hs
  rw [h1, h2, h3, h4] at hne
  exact False.elim (hne (by simpa only [pow_succ, mul_assoc] using he (j + 1)))

end Yamamura.Research.HarmonicSidon
