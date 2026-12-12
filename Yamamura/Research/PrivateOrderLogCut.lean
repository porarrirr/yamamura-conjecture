module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-! Finite erasure-aware counting and reflection for the private-order sieve. -/

@[expose] public section

namespace Yamamura.Research.PrivateOrderLogCut

open scoped BigOperators
open Finset

section Counting

variable {ι B : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*}

/-- One prescribed character pattern defines a product of allowed private fibers.
The fibers may include singular inputs (erased coordinates). -/
theorem pattern_count (fiber : ∀ i, Finset (X i)) :
    #(Fintype.piFinset fiber) = ∏ i, #(fiber i) :=
  Fintype.card_piFinset _

variable [∀ i, DecidableEq (X i)]

/-- A family of nuisance patterns costs only its cardinality, even if singular
coordinates occur in different positions for different inputs. -/
theorem pattern_union_bound [DecidableEq B]
    (patterns : Finset B) (fiber : B → ∀ i, Finset (X i)) (cap : ι → ℕ)
    (h : ∀ b ∈ patterns, ∀ i, #(fiber b i) ≤ cap i) :
    #(patterns.biUnion fun b ↦ Fintype.piFinset (fiber b)) ≤
      #patterns * ∏ i, cap i := by
  calc
    _ ≤ ∑ b ∈ patterns, #(Fintype.piFinset (fiber b)) := card_biUnion_le
    _ ≤ ∑ _b ∈ patterns, ∏ i, cap i :=
      sum_le_sum fun b hb ↦ by
        rw [pattern_count]
        exact prod_le_prod fun i _ ↦ h b hb i
    _ = _ := by simp

/-- If masking a character's singular rows makes a candidate fit, it lies
in the product counted for that nuisance pattern. -/
theorem mem_pattern_of_erasures [DecidableEq B]
    (patterns : Finset B) (domain : ∀ i, Finset (X i))
    (observed : ∀ i, X i → Option Bool) (predicted : B → ι → Bool)
    (x : ∀ i, X i) (b : B) (hb : b ∈ patterns)
    (hx : ∀ i, x i ∈ domain i)
    (hf : ∀ i, observed i (x i) = none ∨ observed i (x i) = some (predicted b i)) :
    x ∈ patterns.biUnion (fun pattern ↦ Fintype.piFinset (fun i ↦
      (domain i).filter (fun z ↦ observed i z = none ∨
        observed i z = some (predicted pattern i)))) := by
  exact mem_biUnion.mpr ⟨b, hb, Fintype.mem_piFinset.mpr
    (fun i ↦ mem_filter.mpr ⟨hx i, hf i⟩)⟩

end Counting

/-- Reflection of a single private residue fixes the full square exponent. -/
theorem reflection_sq (q : ℕ) (x : ZMod q) : (-x)^2 = x^2 := by
  rw [pow_two, pow_two, neg_mul_neg]

/-- If first-packet signs are opposite and the full sign is fixed and
nonzero, the mixed product signs are also opposite and nonzero. -/
theorem reflection_product (a a' j j' : ℤ) (ha : a' = -a) (hj : j' = j)
    (han : a ≠ 0) (hjn : j ≠ 0) :
    a' * j' = -(a*j) ∧ a*j ≠ 0 := by
  subst a'
  subst j'
  exact ⟨neg_mul _ _, mul_ne_zero han hjn⟩

/-- Short detector interval, available BV level, positive leftover prime weight,
and the private factor's Burgess/Weil saving. -/
theorem analytic_budgets :
    (991 : ℚ)/1000 > 49/100 + 1/2 ∧
    1 - 1/128 > (991 : ℚ)/1000 ∧
    (49 : ℚ)/100 + 2*((110:ℚ)/391 - ((110:ℚ)/391)^2/2 +
       ((110:ℚ)/391)^3/3) < 99/100 ∧
    (3:ℚ)/5*(1-4/25)-1/2 = 1/250 := by
  norm_num

end Yamamura.Research.PrivateOrderLogCut
