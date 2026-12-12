module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.Ring

/-!
# Quartic inverse-pair transport
Elementary identities behind the complete-word rational lock, together
with the exact quartic phase anchors. Kummer theory and the ray-prime
argument are in the accompanying research note, not formalized here.
-/

@[expose] public section

namespace Yamamura.QuarticRayTransport

open scoped BigOperators

/-- Reversing just the lower layer changes the oriented depth difference
by twice the lower inverse difference. -/
theorem lower_flip (u v a b : ℤ) :
    ((u + a) - (v + b)) - ((u + b) - (v + a)) = 2 * (a - b) := by ring

/-- This change is visible quartically precisely for opposite lower parities. -/
theorem lower_flip_two_iff (u v a b : ℤ) :
    (((u + a) - (v + b)) - ((u + b) - (v + a))) % 4 = 2 ↔
      (a - b) % 2 = 1 := by
  rw [lower_flip]
  omega

/-- The parity of a complete difference word is the parity of the full depth. -/
theorem pair_diff_parity {α : Type*} (s : Finset α) (a b : α → ZMod 2) :
    (∑ i ∈ s, (a i - b i)) = ∑ i ∈ s, (a i + b i) := by
  simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- One ratio from each inverse pair recovers the full product up to a square. -/
theorem paired_product {α G : Type*} [CommGroup G]
    (s : Finset α) (a b : α → G) :
    (∏ i ∈ s, a i * b i) =
      (∏ i ∈ s, a i / b i) * (∏ i ∈ s, b i)^2 := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [pow_two, ← mul_assoc, div_mul_cancel]

/-- Squaring the scalar product and the relative product gives the same
quartic character, as their quotient is a fourth power. -/
theorem complete_quartic_lock {α G H : Type*} [CommGroup G] [CommMonoid H]
    (s : Finset α) (a b : α → G) (χ : G →* H) (hχ : ∀ x, (χ x)^4 = 1) :
    χ ((∏ i ∈ s, a i * b i)^2) =
      (∏ i ∈ s, χ (a i / b i))^2 := by
  rw [paired_product, map_pow, map_mul, mul_pow, map_prod χ, map_pow, ← pow_mul]
  have ht : (χ (∏ i ∈ s, b i))^(2*2) = 1 := hχ _
  rw [ht, mul_one]

/-- A word of phases whose projected scalar parity is even at every source
stays even after an arbitrary weighted combination. -/
theorem weighted_scalar_lock {α : Type*} (s : Finset α) (phase coeff : α → ZMod 2)
    (hz : ∀ i ∈ s, phase i = 0) :
    ∑ i ∈ s, coeff i * phase i = 0 := by
  exact Finset.sum_eq_zero fun i hi => by simp [hz i hi]

/-- Two exactly matching relative mirrors with distinct scalar evaluations
certify that the scalar class is outside the selected Kummer subgroup. -/
theorem scalar_independent_of_mirrors {G H : Type*} [Group G] [Group H]
    (S : Set G) (χ ψ : G →* H) (hs : ∀ x ∈ S, χ x = ψ x)
    {c : G} (hc : χ c ≠ ψ c) : c ∉ Subgroup.closure S := by
  have h : Subgroup.closure S ≤ χ.eqLocus ψ :=
    (Subgroup.closure_le (χ.eqLocus ψ)).mpr (fun x hx => hs x hx)
  exact fun hm => hc (h hm)

private def fourthWord (p : ℕ) (ratios : List ℕ) : List ℕ :=
  ratios.map fun x => Nat.powMod x ((p-1)/4) p

example : fourthWord 27361 [2733,11484,17337] = [1,24379,2982] ∧
    fourthWord 27361 [16332,5078,13291] = [27360,2982,24379] := by decide

example : fourthWord 30241 [22522,8643,4597] = [1,15434,14807] ∧
    fourthWord 30241 [9890,14160,21021] = [30240,14807,15434] := by decide

example : jacobiSym 4 19 = 1 ∧ jacobiSym 4003 27361 = -1 ∧
    jacobiSym 15842 30241 = 1 := by norm_num

example : jacobiSym 109 2593 = -1 ∧ jacobiSym 16898 32257 = -1 ∧
    jacobiSym 18713 19009 = 1 := by norm_num

/-- These four exact quartic character rows separate every exponent vector
in the free order-four model, not just the binary reductions. -/
example : ∀ a b c d : ZMod 4,
    3*a+c+3*d = 0 → 2*a+3*b+c+3*d = 0 → b+2*c+2*d = 0 →
      3*a+2*b+c = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  decide

example : fourthWord 577 [134,435,366,202] = [24,1,553,24] ∧
    fourthWord 6337 [706,2668,2905,3066] = [6336,6159,178,6159] ∧
    fourthWord 8353 [5536,5621,520,5130] = [1,2688,8352,8352] ∧
    fourthWord 13249 [7327,10808,11939,1741] = [12321,13248,928,1] := by
  decide

example : fourthWord 27361 [1285,8945,15056,18303] = [24379,1,2982,1] ∧
    fourthWord 75169 [17150,6543,44216,402] = [867,1,74302,1] ∧
    jacobiSym 18940 75169 = 1 := by
  norm_num [fourthWord]

def packetMasks : List ℕ := [161,923,345,747,524,514,905,949,285,139]

private def packetInverseMasks : List ℕ := [786,285,643,942,351,178,903,929,608,317]

def bitMatrix (m : List ℕ) (i j : Fin 10) : ZMod 2 :=
  ((((m[i.val]?.getD 0) >>> j.val) % 2 : ℕ) : ZMod 2)

private theorem packet_left_inverse :
    ∀ i j : Fin 10,
      (∑ k : Fin 10, bitMatrix packetInverseMasks i k * bitMatrix packetMasks k j) =
        if i = j then 1 else 0 := by decide

/-- The ten checked rows have trivial kernel over F₂. -/
theorem packet_rank_ten (v : Fin 10 → ZMod 2)
    (h : ∀ j, ∑ k, bitMatrix packetMasks j k * v k = 0) (i : Fin 10) : v i = 0 := by
  calc
    v i = ∑ j : Fin 10, (if i = j then 1 else 0) * v j := by simp
    _ = ∑ j : Fin 10,
        (∑ k, bitMatrix packetInverseMasks i k * bitMatrix packetMasks k j) * v j := by
          simp_rw [packet_left_inverse]
    _ = ∑ k : Fin 10, bitMatrix packetInverseMasks i k *
          (∑ j, bitMatrix packetMasks k j * v j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
    _ = 0 := by simp only [h, mul_zero, Finset.sum_const_zero]

end Yamamura.QuarticRayTransport
