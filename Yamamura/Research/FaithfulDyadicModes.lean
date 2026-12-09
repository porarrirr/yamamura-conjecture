module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# A Fourier mode eliminates columns fixed by a nontrivial decomposition element

The signed Hilbert reciprocity identity uses this elementary calculation
to detect splitting in an actual odd-degree subfield. The class-field
and cyclotomic arguments are given separately.
-/

public section

namespace Yamamura.FaithfulDyadicModes

open scoped BigOperators

variable {G K : Type*} [Group G] [Fintype G] [Field K]

/-- The moment of a column at one multiplicative character. -/
noncomputable def moment (χ : G →* K) (b : G → K) : K :=
  ∑ g, b g * χ g

/-- Evaluating a cyclic correlation at a multiplicative character factors
it into the two moments, with the character inverted on the first input. -/
theorem moment_correlation (χ : G →* K) (t a : G → K) :
    moment χ (fun g => ∑ j, t j * a (j*g)) =
      (∑ j, t j * χ (j⁻¹)) * moment χ a := by
  classical
  have hpoint (j g : G) : χ (j⁻¹) * χ (j*g) = χ g := by
    rw [← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hmove (j : G) :
      (∑ g, t j * a (j*g) * χ g) = (t j * χ (j⁻¹)) * moment χ a := calc
    (∑ g, t j * a (j*g) * χ g) =
        ∑ g, (t j * χ (j⁻¹)) * (a (j*g) * χ (j*g)) := by
          apply Finset.sum_congr rfl
          intro g _
          rw [← hpoint j g]
          ring
    _ = (t j * χ (j⁻¹)) * (∑ g, a (j*g) * χ (j*g)) := by rw [Finset.mul_sum]
    _ = (t j * χ (j⁻¹)) * moment χ a := by
          congr 1
          exact Fintype.sum_equiv (Equiv.mulLeft j) _ _ (fun _ => rfl)
  unfold moment at *
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [hmove]

/-- A column invariant under left multiplication by a decomposition
element cannot have a nonzero Fourier mode moved by that element. -/
theorem moment_vanishes (χ : G →* K) (b : G → K) (h : G)
    (hinv : ∀ g, b (h * g) = b g) (hχ : χ h ≠ 1) :
    moment χ b = 0 := by
  classical
  have hsum : (∑ g, b (h * g) * χ (h * g)) = moment χ b := by
    exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)
  have hscale : χ h * moment χ b = moment χ b := calc
    χ h * moment χ b = ∑ g, χ h * (b g * χ g) := by
      unfold moment
      rw [Finset.mul_sum]
    _ = ∑ g, b (h * g) * χ (h * g) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [hinv, map_mul, mul_left_comm]
    _ = moment χ b := hsum
  have hz : (χ h - 1) * moment χ b = 0 := by
    rw [sub_mul, one_mul, hscale, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hχ)

/-- If a finite signed identity has a nonzero selected mode, some marked
column has nonzero coefficient and its decomposition elements lie in
the character kernel. -/
theorem some_surviving_column {ι : Type*} (s : Finset ι)
    (χ : G →* K) (b : ι → G → K) (v : ι → K) (H : ι → Set G)
    (hinv : ∀ i ∈ s, ∀ h ∈ H i, ∀ g, b i (h*g) = b i g)
    (h : (∑ i ∈ s, v i * moment χ (b i)) ≠ 0) :
    ∃ i ∈ s, v i ≠ 0 ∧ moment χ (b i) ≠ 0 ∧ ∀ h ∈ H i, χ h = 1 := by
  classical
  have hrow : ∃ i ∈ s, v i * moment χ (b i) ≠ 0 := by
    by_contra hn
    apply h
    apply Finset.sum_eq_zero
    intro i hi
    by_contra h0
    exact hn ⟨i,hi,h0⟩
  obtain ⟨i,hi,hn⟩ := hrow
  refine ⟨i,hi,?_,?_,?_⟩
  · intro hv
    exact hn (by rw [hv, zero_mul])
  · intro hm
    exact hn (by rw [hm, mul_zero])
  · intro j hj
    by_contra hjχ
    exact hn (by rw [moment_vanishes χ (b i) j (hinv i hi j hj) hjχ, mul_zero])

/-- Binary cyclic correlation, written in the same orientation as the
dyadic and odd-prime reciprocity arrays. -/
def bits (m : ℕ) (a t : List ℕ) : List ℕ :=
  (List.range m).map fun g =>
    ((List.range m).foldl (fun u j => u + t[j]! * a[(j+g)%m]!) 0) % 2

theorem degree_nine_signal :
    bits 9 [0,0,1,1,0,0,0,0,1] [0,1,0,1,1,1,0,1,1] =
      [0,0,1,0,1,0,1,1,0] := by decide

theorem degree_eleven_signal :
    bits 11 [0,0,0,0,1,1,1,1,1,0,0] [1,1,1,0,0,1,0,0,1,1,0] =
      [0,1,0,1,1,1,0,0,1,0,1] := by decide

theorem degree_seven_signal :
    bits 7 [1,0,0,1,1,0,1] [0,1,0,0,0,1,0] =
      [0,1,0,1,0,0,0] := by decide

/-- Add the class of the extra prime 5 at conductor 127. The full
cubic push is zero, but the degree-nine word is not. -/
theorem composite_degree_nine_word :
    bits 9 [0,0,1,1,0,0,0,0,1] [1,0,1,1,0,0,0,0,1] =
      [1,1,1,0,1,1,1,0,0] := by decide

def foldModThree (a : List ℕ) : List ℕ :=
  (List.range 3).map fun j => (a[j]! + a[j+3]! + a[j+6]!) % 2

theorem composite_cubic_digit_zero :
    foldModThree [1,0,1,1,0,0,0,0,1] = [0,0,0] := by decide

end Yamamura.FaithfulDyadicModes
