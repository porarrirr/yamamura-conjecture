module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Truncating an abelian difference operator on signed valuation rows

A row is indexed by the Galois group, with repetitions when a place
has nontrivial stabilizer. The real entries can absorb the local weights.
The hypotheses of the final inequality say which rows are fixed by a
selected translate, and which rows are covered by a set of omitted translates.
-/

public section
namespace Yamamura.Research.SplitOrderFilter

variable {G : Type*} [CommGroup G]

/-- Apply one difference for each selected translate. -/
noncomputable def applyDiff : List G → (G → ℝ) → G → ℝ
  | [], v => v
  | u :: us, v => fun x => applyDiff us v x - applyDiff us v (u * x)

/-- A stabilizer anywhere on the list kills the entire row. -/
theorem vanish (v : G → ℝ) (u : G) (hv : ∀ x, v (u * x) = v x)
    (us : List G) (hu : u ∈ us) : ∀ x, applyDiff us v x = 0 := by
  have stable (ts : List G) : ∀ x, applyDiff ts v (u * x) = applyDiff ts v x := by
    induction ts with
    | nil => exact hv
    | cons t ts ih =>
      intro x
      simp only [applyDiff, ih, mul_left_comm t u x]
  induction us with
  | nil => simp at hu
  | cons t ts ih =>
    intro x
    rcases List.mem_cons.mp hu with rfl | h
    · exact sub_eq_zero.mpr (stable ts x).symm
    · simp only [applyDiff, ih h, sub_self]

variable [Fintype G]

noncomputable def mass (v : G → ℝ) : ℝ := ∑ x, |v x|

/-- Each extra translate costs at most a factor of two. -/
theorem mass_le (us : List G) (v : G → ℝ) :
    mass (applyDiff us v) ≤ 2 ^ us.length * mass v := by
  induction us with
  | nil => simp [applyDiff]
  | cons u us ih =>
    let f := applyDiff us v
    calc
      mass (applyDiff (u :: us) v) ≤ ∑ x, (|f x| + |f (u * x)|) :=
        Finset.sum_le_sum fun x _ => abs_sub _ _
      _ = 2 * mass f := by
        rw [Finset.sum_add_distrib, two_mul]
        exact congrArg ((∑ x, |f x|) + ·) (Equiv.sum_comp (Equiv.mulLeft u) (fun x => |f x|))
      _ ≤ 2 * (2 ^ us.length * mass v) := mul_le_mul_of_nonneg_left ih zero_le_two
      _ = 2 ^ (u :: us).length * mass v := by rw [List.length_cons, pow_succ', mul_assoc]

/-- Common absolute depth across a nonempty set of translates. -/
noncomputable def common (v : G → ℝ) (T : Finset G) (hT : T.Nonempty) : ℝ :=
  ∑ x, T.inf' hT fun t => |v (t * x)|

variable {P I : Type*}

/-- Keep the split rows. The omitted orders enter via their intersections,
with no disjointness assumption on their supports. The majorant w
can be twice the unpaired input to a conjugation difference. -/
theorem truncate (rows : Finset P) (split : P → Prop) [DecidablePred split]
    (v w : P → G → ℝ) (major : ∀ p ∈ rows, mass (v p) ≤ mass (w p))
    (us : List G) (tail : Finset I)
    (T : I → Finset G) (hT : ∀ i, (T i).Nonempty)
    (cover : ∀ p ∈ rows, ¬split p →
      (∃ u ∈ us, ∀ x, v p (u * x) = v p x) ∨
      (∃ i ∈ tail, ∀ t ∈ T i, ∀ x, w p (t * x) = w p x)) :
    ∑ p ∈ rows, mass (applyDiff us (v p)) ≤
      2 ^ us.length * ((∑ p ∈ rows, if split p then mass (v p) else 0) +
        ∑ i ∈ tail, ∑ p ∈ rows, common (w p) (T i) (hT i)) := by
  rw [Finset.sum_comm (s := tail), ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hn (i : I) (_hi : i ∈ tail) : 0 ≤ common (w p) (T i) (hT i) :=
    Finset.sum_nonneg fun _ _ => Finset.le_inf' _ _ fun _ _ => abs_nonneg _
  have hb : 0 ≤ (2 : ℝ) ^ us.length := pow_nonneg zero_le_two _
  split
  · exact (mass_le us (v p)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Finset.sum_nonneg hn)) hb)
  · rename_i h
    rw [zero_add]
    rcases cover p hp h with ⟨u, hu, hv⟩ | ⟨i, hi, hv⟩
    · have hz : mass (applyDiff us (v p)) = 0 := by
        simp [mass, vanish (v p) u hv us hu]
      rw [hz]
      exact mul_nonneg hb (Finset.sum_nonneg hn)
    · apply (mass_le us (v p)).trans
      apply mul_le_mul_of_nonneg_left _ hb
      apply (major p hp).trans
      apply le_trans _ (Finset.single_le_sum hn hi)
      exact Finset.sum_le_sum fun x _ => Finset.le_inf' _ _ fun t ht => by rw [hv t ht x]

/-- An elementary substitute for diagonalizing the two commuting
translations. The energy of three successive entries is zero. -/
theorem period_three (u t : G) (v : G → ℝ) (h : ∀ x, v (t * x) = v x + v (u * x)) :
    ∀ x, v (u ^ 3 * x) = v x := by
  have shift (a : G) : ∑ x, v (a * x) ^ 2 = ∑ x, v x ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft a) (fun x => v x ^ 2)
  let g := fun x => v x + v (u * x) + v (u * (u * x))
  have hsq (x : G) : g x ^ 2 =
      v ((t * t) * x) ^ 2 - v (t * x) ^ 2 - v ((t * u) * x) ^ 2 +
      v x ^ 2 - v (u * x) ^ 2 + v ((u * u) * x) ^ 2 := by
    dsimp [g]
    simp only [mul_assoc, h, mul_left_comm u t]
    ring
  have hz : ∑ x, g x ^ 2 = 0 := by
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, shift]
    ring
  have hg (x : G) : g x = 0 := by
    have hle : g x ^ 2 ≤ 0 := hz ▸
      Finset.single_le_sum (f := fun y => g y ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ x)
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  intro x
  have h₁ := hg (u * x)
  have h₂ := hg x
  dsimp [g] at h₁ h₂
  rw [pow_succ, pow_two, mul_assoc, mul_assoc]
  linarith only [h₁, h₂]

/-- If the order of u is prime to three then 1 + u - t has trivial
kernel on real-valued functions, where u and t act by translation. -/
theorem trivial_kernel (u t : G) (v : G → ℝ) {q : ℕ} (hu : u ^ q = 1)
    (hq : q % 3 ≠ 0) (h : ∀ x, v (t * x) = v x + v (u * x)) : ∀ x, v x = 0 := by
  have hpow (r : ℕ) : ∀ x, v (u ^ (3 * r) * x) = v x := by
    induction r with
    | zero => simp
    | succ r ih =>
      intro x
      rw [Nat.mul_succ, add_comm, pow_add, mul_assoc, period_three u t v h, ih]
  have he : ∃ r : ℕ, u ^ (3 * r) = u := by
    by_cases hq' : q % 3 = 1
    · refine ⟨(2 * q + 1) / 3, ?_⟩
      rw [show 3 * ((2 * q + 1) / 3) = q + q + 1 by omega, pow_succ, pow_add, hu, one_mul, one_mul]
    · refine ⟨(q + 1) / 3, ?_⟩
      rw [show 3 * ((q + 1) / 3) = q + 1 by omega, pow_succ, hu, one_mul]
  obtain ⟨r, hr⟩ := he
  have hfix := hpow r
  rw [hr] at hfix
  have ht : ∑ x, v (t * x) ^ 2 = ∑ x, v x ^ 2 :=
    Equiv.sum_comp (Equiv.mulLeft t) (fun x => v x ^ 2)
  have hs : ∑ x, v x ^ 2 = 0 := by
    have hid (x : G) : v (t * x) ^ 2 = 4 * v x ^ 2 := by rw [h, hfix]; ring
    simp only [hid, ← Finset.mul_sum] at ht
    linarith
  intro x
  have hb : v x ^ 2 ≤ ∑ y, v y ^ 2 :=
    Finset.single_le_sum (f := fun y => v y ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  rw [hs] at hb
  exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))

end Yamamura.Research.SplitOrderFilter
