module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.DisjointShortDetectors

open scoped BigOperators

/-- The finite-prime part of the weighted (n_0)-sum precisely cancels the
linear sieve's change for a prime (1 mod 4). -/
theorem gaussian_euler_factor (q : ℚ) (h : 2 < q) :
    1 + ((1 - 1/(q-1))⁻¹)/(q-1) = (1 - 1/(q-1))⁻¹ := by
  have h₁ : q-1 ≠ 0 := by linarith
  have h₂ : q-2 ≠ 0 := by linarith
  have hf : 1 - 1/(q-1) = (q-2)/(q-1) := by
    field_simp
    ring
  rw [hf, inv_div]
  field_simp
  ring

/-- Local factor of the quadratic Selberg form. -/
theorem selberg_local_factor (g : ℚ) (h : g ≠ 0) (h' : g ≠ 1) :
    1 + (g/(1-g))⁻¹ = g⁻¹ := by
  have hd : 1-g ≠ 0 := by intro e; apply h'; linarith
  field_simp
  ring

/-- Exactly multiply the bad-class counts when the root residues are
unrestricted on a product of finite CRT coordinates. -/
theorem finite_miss_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → Type*) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (bad : (i : ι) → Finset (A i)) :
    Fintype.card {x : (i : ι) → A i // ∀ i, x i ∈ bad i} =
      ∏ i, (bad i).card := by
  classical
  let e : {x : (i : ι) → A i // ∀ i, x i ∈ bad i} ≃
      ((i : ι) → {x : A i // x ∈ bad i}) :=
    ⟨fun x i => ⟨x.val i, x.property i⟩,
      fun x => ⟨fun i => (x i).val, fun i => (x i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp

/-- A shared shifted-prime factor also divides the gap between the probes. -/
theorem common_shift_factor_le_gap {p q l : ℕ}
    (hp : 1 ≤ p) (hpq : p < q) (ha : l ∣ p - 1) (hb : l ∣ q - 1) :
    l ≤ q-p := by
  have hd : l ∣ (q-1)-(p-1) := Nat.dvd_sub hb ha
  have he : (q-1)-(p-1) = q-p := by omega
  rw [he] at hd
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hpq) hd

/-- A detector equal to minus one modulo a forbidden odd prime sees
that prime as a quadratic residue. -/
theorem minus_one_progression_residue {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 3) (hq2 : q ≠ 2)
    (hres : (p : ℤ) % q = (-1 : ℤ) % q) :
    legendreSym p (q : ℤ) = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hqo : q % 2 = 1 :=
    (Nat.Prime.mod_two_eq_one_iff_ne_two (Fact.out : Nat.Prime q)).mpr hq2
  have hr : legendreSym q (p : ℤ) = legendreSym q (-1) := by
    calc
      legendreSym q (p : ℤ) = legendreSym q ((p : ℤ) % q) := legendreSym.mod q _
      _ = legendreSym q ((-1 : ℤ) % q) := by rw [hres]
      _ = legendreSym q (-1) := (legendreSym.mod q _).symm
  rw [legendreSym.quadratic_reciprocity' hq2 hp2, hr, legendreSym.at_neg_one hq2,
    ZMod.χ₄_eq_neg_one_pow hqo, Nat.mul_comm (q/2) (p/2), pow_mul,
    ZMod.neg_one_pow_div_two_of_three_mod_four hp4, ← mul_pow]
  norm_num

/-- A negative unit character is an odd-valuation witness outside the
finite forbidden support once the primes on that support are squares
at the detector. -/
theorem forced_odd_outside {ι : Type*} (P B : Finset ι)
    (χ : ι → ℤ) (v : ι → ℕ)
    (hχ : ∀ i ∈ P, χ i = 1 ∨ χ i = -1)
    (hB : ∀ i ∈ P, i ∈ B → χ i = 1)
    (hneg : ∏ i ∈ P, χ i ^ v i = -1) :
    ∃ i ∈ P, i ∉ B ∧ χ i = -1 ∧ Odd (v i) := by
  classical
  by_contra! hh
  have hone : ∏ i ∈ P, χ i ^ v i = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rcases hχ i hi with h | h
    · simp [h]
    · have hout : i ∉ B := by
        intro hbi
        have he := hB i hi hbi
        omega
      rw [h, neg_one_pow_eq_one_iff_even (by decide)]
      exact hh i hi hout h
  omega

/-- If negation flips one sign and the Gaussian rotation flips the other,
the four possible sign pairs all occur. -/
theorem four_sign_pairs (x y z a b : ℤ)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hz : z = 1 ∨ z = -1) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) :
    (a,b) ∈ [(x,y),(-x,y),(z,-y),(-z,-y)] := by
  rcases hx with h|h <;> rcases hy with j|j <;> rcases hz with k|k <;>
    rcases ha with h'|h' <;> rcases hb with j'|j' <;> simp [h,j,k,h',j']

/-- A rank-two observed matrix cannot arise from actual parity rows
all lying in one binary line; weights at forbidden primes vanish. -/
theorem rank_two_forced_outside {ι : Type*} [DecidableEq ι] (P B : Finset ι)
    (x y a b : ι → ZMod 2)
    (hB : ∀ i ∈ P, i ∈ B → x i = 0 ∧ y i = 0)
    (hdet : (∑ i ∈ P, x i*a i)*(∑ j ∈ P, y j*b j) -
      (∑ i ∈ P, x i*b i)*(∑ j ∈ P, y j*a j) ≠ 0) :
    ∃ i ∈ P, i ∉ B ∧ ∃ j ∈ P, j ∉ B ∧ a i*b j-b i*a j ≠ 0 := by
  by_contra! hn
  apply hdet
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hbi : i ∈ B
  · rw [(hB i hi hbi).1]
    simp
  by_cases hbj : j ∈ B
  · rw [(hB j hj hbj).2]
    simp
  calc
    x i*a i * (y j*b j) - x i*b i * (y j*a j)
        = x i*y j*(a i*b j-b i*a j) := by ring
    _ = 0 := by rw [hn i hi hbi j hj hbj, mul_zero]

end Yamamura.Research.DisjointShortDetectors
