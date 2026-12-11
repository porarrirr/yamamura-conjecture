module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.NatSqrt

@[expose] public section

namespace Yamamura.Research.PackedQ3

open scoped BigOperators

def dot {ι : Type*} [Fintype ι] (w a : ι → ZMod 2) : ZMod 2 :=
  ∑ i, w i * a i

theorem signed_support {ι : Type*} [Fintype ι] (S : Finset ι)
    (w a : ι → ZMod 2) (hw : ∀ i ∈ S, w i = 0)
    (hd : dot w a = 1) : ∃ i, i ∉ S ∧ a i ≠ 0 := by
  classical
  by_contra! h
  have hzero : dot w a = 0 := Finset.sum_eq_zero (fun i _ => by
    by_cases hi : i ∈ S
    · rw [hw i hi, zero_mul]
    · rw [h i hi, mul_zero])
  rw [hzero] at hd
  exact zero_ne_one hd

theorem three_masks_force_independence {ι : Type*} [Fintype ι]
    (S : Finset ι) (x y z a b : ι → ZMod 2)
    (hx : ∀ i ∈ S, x i = 0) (hy : ∀ i ∈ S, y i = 0)
    (hz : ∀ i ∈ S, z i = 0)
    (hxa : dot x a = 1) (hyb : dot y b = 1)
    (hzm : dot z (fun i => a i + b i) = 1) (u v : ZMod 2)
    (hone : ∀ i, i ∉ S → u*a i + v*b i = 0) : u=0 ∧ v=0 := by
  have hcases : ∀ w : ZMod 2, w=0 ∨ w=1 := by decide
  obtain rfl | rfl := hcases u
  · obtain rfl | rfl := hcases v
    · exact ⟨rfl,rfl⟩
    · obtain ⟨i, hi, hn⟩ := signed_support S y b hy hyb
      exact False.elim (hn (by simpa using hone i hi))
  · obtain rfl | rfl := hcases v
    · obtain ⟨i, hi, hn⟩ := signed_support S x a hx hxa
      exact False.elim (hn (by simpa using hone i hi))
    · obtain ⟨i, hi, hn⟩ := signed_support S z _ hz hzm
      exact False.elim (hn (by simpa using hone i hi))

theorem erase_controls (a b sa sb : Bool) :
    (!(sa || sb) && (a ^^ b)) =
      ((!sa && !sb) && (a ^^ b)) := by decide +revert

def lowerRoot (k : ℕ) : ℕ :=
  let t := (3 * 2^k / 2 - 1).sqrt + 1
  t + (1 - t % 2)

def upperRoot (k : ℕ) : ℕ := (7 * 2^k / 4 - 1).sqrt

def blockCount (k : ℕ) : ℕ := (upperRoot k - lowerRoot k) / 2 + 1

set_option exponentiation.threshold 1000 in
theorem finite_interval_arithmetic :
    lowerRoot 53 = 116235963 ∧ lowerRoot 68 = 21040956675 ∧
    blockCount 68 = 842937017 ∧
    ((List.range 16).map (fun j => blockCount (53+j))).sum = 2866724938 := by
  norm_num [List.range_succ, blockCount, lowerRoot, upperRoot]

end Yamamura.Research.PackedQ3

