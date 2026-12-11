module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.CompleteQ3

open scoped BigOperators

theorem square_step {R : Type*} [Monoid R] (r : R) (s : ℕ) :
    r ^ ((s + 2)^2) = r ^ (s^2) * r ^ (4*(s+1)) := by
  rw [← pow_add]
  congr 1
  ring

theorem increment_step {R : Type*} [Monoid R] (r : R) (s : ℕ) :
    r ^ (4*((s+2)+1)) = r ^ (4*(s+1)) * r^8 := by
  rw [← pow_add]
  congr 1

def dot {ι : Type*} [Fintype ι] (x a : ι → ZMod 2) : ZMod 2 :=
  ∑ i, x i * a i

theorem surviving_coordinate {ι : Type*} [Fintype ι] (S : Finset ι)
    (x a : ι → ZMod 2) (hx : ∀ i ∈ S, x i = 0) (hxa : dot x a = 1) :
    ∃ i, i ∉ S ∧ a i ≠ 0 := by
  classical
  by_contra! h
  have hz : dot x a = 0 := by
    unfold dot
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · simp [hx i hi]
    · simp [h i hi]
  rw [hz] at hxa
  exact zero_ne_one hxa

theorem two_distinct_coordinates {ι : Type*} [Fintype ι] (S : Finset ι)
    (x y a b : ι → ZMod 2)
    (hx : ∀ i ∈ S, x i = 0) (hy : ∀ i ∈ S, y i = 0)
    (hxa : dot x a = 1) (hxb : dot x b = 0) (hyb : dot y b = 1) :
    ∃ i j, i ≠ j ∧ i ∉ S ∧ j ∉ S ∧
      (a i ≠ 0 ∨ b i ≠ 0) ∧ (a j ≠ 0 ∨ b j ≠ 0) := by
  classical
  obtain ⟨i, hiS, hai⟩ := surviving_coordinate S x a hx hxa
  by_contra! h
  have hn (j : ι) (hji : j ≠ i) (hjS : j ∉ S) :
      a j = 0 ∧ b j = 0 :=
    h i j (Ne.symm hji) hiS hjS (Or.inl hai)
  have collapse (z c : ι → ZMod 2) (hz : ∀ j ∈ S, z j = 0)
      (hc : ∀ j, j ≠ i → j ∉ S → c j = 0) : dot z c = z i * c i := by
    unfold dot
    apply Finset.sum_eq_single i
    · intro j _ hji
      by_cases hj : j ∈ S
      · simp [hz j hj]
      · simp [hc j hji hj]
    · simp
  rw [collapse x a hx (fun j hj hS => (hn j hj hS).1)] at hxa
  rw [collapse x b hx (fun j hj hS => (hn j hj hS).2)] at hxb
  rw [collapse y b hy (fun j hj hS => (hn j hj hS).2)] at hyb
  have hxi : x i ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hxa
    exact zero_ne_one hxa
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbi : b i = 0 := (mul_eq_zero.mp hxb).resolve_left hxi
  rw [hbi, mul_zero] at hyb
  exact zero_ne_one hyb

def lowerRoot (k : ℕ) : ℕ :=
  let t := (3 * 2^k / 2 - 1).sqrt + 1
  t + (1 - t % 2)

def upperRoot (k : ℕ) : ℕ := (7 * 2^k / 4 - 1).sqrt

def blockCount (k : ℕ) : ℕ := (upperRoot k - lowerRoot k) / 2 + 1

set_option exponentiation.threshold 1000 in
theorem interval_arithmetic :
    lowerRoot 26 = 10035 ∧ upperRoot 26 = 10836 ∧
    lowerRoot 52 = 82191239 ∧ upperRoot 52 = 88776682 ∧
    ((List.range 27).map (fun j => blockCount (26+j))).sum = 11241088 := by
  norm_num [List.range_succ, blockCount, lowerRoot, upperRoot]

theorem safe_panel_forces_mod_twelve (p d : ℕ) (h : p=2*d+1)
    (h8 : p%8=3) (hd : d%3≠0) (hp : p%3≠0) : p%12=11 := by
  have hd2 : d%3=2 := by omega
  have hp2 : p%3=2 := by omega
  have hp4 : p%4=3 := by omega
  omega

end Yamamura.Research.CompleteQ3

