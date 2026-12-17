module

public import Yamamura.Research.GridSieve
public import Yamamura.Research.GridRecovery
public import Yamamura.Research.OddSquareReduction
import all Yamamura.Research.GridSieve
import all Yamamura.Research.OddSquareReduction
import Mathlib.GroupTheory.OrderOfElement

/-! # Short residue lists from a common grid of second-band tests -/

public section
namespace Yamamura.Research.ResidualGrid

open Finset GridSieve GridRecovery OddSquare

variable {ι α β κ : Type*}

/-- The label gives an exponent for every edge of the grid. -/
def Pass (p : ι → ℕ) (r : ι → α → ℕ) (i : ι) (x : α) : Prop :=
  IsSquare (3 * (2 ^ r i x + 1) : ZMod (p i))

open Classical in
noncomputable def weight (p : ι → ℕ) (r : ι → α → ℕ) (i : ι) (x : α) : ℝ :=
  if Pass p r i x then 1 else 0

open Classical in
noncomputable def allowed (p : ι → ℕ) (r : ι → α → ℕ) (X : Finset α)
    (E : Finset ι) : Finset α :=
  X.filter fun x => ∀ i ∈ E, Pass p r i x

theorem allowed_mass (p : ι → ℕ) (r : ι → α → ℕ) (X : Finset α) (E : Finset ι) :
    ((allowed p r X E).card : ℝ) = mass X (weight p r) E := by
  classical
  unfold mass allowed
  rw [← sum_boole]
  apply sum_congr rfl
  intro x _
  split
  next h => exact (prod_eq_one fun i hi => ite_eq_left (h i hi)).symm
  next h =>
    push Not at h
    obtain ⟨i, hi, hf⟩ := h
    exact (prod_eq_zero hi (show weight p r i x = 0 from ite_eq_right hf)).symm

/-- A root that escaped every second-band test belongs to the simultaneous
list. In particular the zero value must not be discarded. -/
theorem survives (X : Finset α) (E : Finset ι) (p d : ι → ℕ) (r : ι → α → ℕ)
    {m : ℕ} (hm : Residual m) {u : α} (hu : u ∈ X)
    (hband : ∀ i ∈ E, (p i).Prime ∧ 5 ≤ p i ∧
      ∃ e : ℕ, 0 < e ∧ 2 * (p i)^e ≤ m^2 ∧ m^2 < 3 * (p i)^e)
    (hper : ∀ i ∈ E, (2 : ZMod (p i)) ^ d i = 1)
    (hrep : ∀ i ∈ E, m^2 ≡ r i u [MOD d i]) :
    u ∈ allowed p r X E := by
  classical
  refine mem_filter.mpr ⟨hu, fun i hi => ?_⟩
  have he := pow_eq_pow_of_modEq (hrep i hi) (hper i hi)
  unfold Pass
  rw [← he]
  by_contra h
  obtain ⟨hp, h5, hv⟩ := hband i hi
  exact hm.2.2.2 _ ⟨hp, h5, hv, h⟩

/-- Given the local discrepancy and the grid size inequality, a specified
residual root hits a short list at some coordinate. The coordinate map f
in the application reads the exponent residue modulo the vertex prime. -/
theorem residual_list [DecidableEq ι] [DecidableEq β] (X : Finset α) (E : Finset ι) (p d : ι → ℕ) (r : ι → α → ℕ)
    {m : ℕ} (hm : Residual m) {u : α} (hu : u ∈ X)
    (hband : ∀ i ∈ E, (p i).Prime ∧ 5 ≤ p i ∧
      ∃ e : ℕ, 0 < e ∧ 2 * (p i)^e ≤ m^2 ∧ m^2 < 3 * (p i)^e)
    (hper : ∀ i ∈ E, (2 : ZMod (p i)) ^ d i = 1)
    (hrep : ∀ i ∈ E, m^2 ≡ r i u [MOD d i])
    (N : ι → Finset ι) (outside : ι → α → β) {B : ℕ} {a b δ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hd : 0 ≤ δ)
    (hslack : δ ≤ (b - a) * b ^ B)
    (hdeg : ∀ i ∈ E, (N i).card ≤ B)
    (hfar : ∀ i ∈ E, ∀ j ∈ E, j ≠ i → j ∉ N i →
      ∀ x ∈ X, ∀ y ∈ X, outside i x = outside i y → r j x = r j y)
    (hmix : ∀ i ∈ E, ∀ S ⊆ E, i ∉ S → S ⊆ N i → ∀ z ∈ X.image (outside i),
      (∑ x ∈ X.filter (fun x => outside i x = z),
        (weight p r i x - a) * ∏ j ∈ S, weight p r j x) ≤
          δ * ((X.filter fun x => outside i x = z).card : ℝ))
    (f : κ → α → ℕ) (k : κ → ℕ) (order : List κ)
    (hsize : b ^ E.card * (X.card : ℝ) < ((order.map k).prod : ℕ)) :
    ∃ l i t, order = l ++ i :: t ∧
      f i u ∈ heavy (completions f u (allowed p r X E) l) (f i) (k i) ∧
      (heavy (completions f u (allowed p r X E) l) (f i) (k i)).card ≤ k i := by
  apply recover f k u order _ (survives X E p d r hm hu hband hper hrep)
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [allowed_mass]
  refine lt_of_le_of_lt (grid_bound X E (weight p r) N outside ha hab hb hd hslack hdeg
    ?_ ?_ hmix) hsize
  · intro j _ x _
    unfold weight
    split <;> simp
  · intro i hi j hj hne hn x hx y hy he
    have heq : Pass p r j x ↔ Pass p r j y := by
      unfold Pass
      rw [hfar i hi j hj hne hn x hx y hy he]
    unfold weight
    split
    next h => exact (ite_eq_left (heq.mp h)).symm
    next h => exact (ite_eq_right (mt heq.mpr h)).symm

end Yamamura.Research.ResidualGrid
