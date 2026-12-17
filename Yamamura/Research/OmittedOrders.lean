module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity

/-! # Summing the loss of local orders when primes disappear from a conductor -/

public section
namespace Yamamura.Research.OmittedOrders

open Finset

variable (S : Finset ℕ) (f : ℕ → ℕ)

/-- The lcm of orders away from the omitted primes. -/
def kept (u : ℕ) := (S.filter fun r => ¬ r ∣ u).lcm f

def loss (u : ℕ) := S.lcm f / kept S f u

/-- All omitted sets with the same loss must contain these primes. -/
def forced (b : ℕ) := S.filter fun r => ¬ f r ∣ S.lcm f / b

def weight (b : ℕ) := ∏ r ∈ forced S f b, r

theorem forced_bound (hp : ∀ r ∈ S, Nat.Prime r)
    (hf : ∀ r ∈ S, 0 < f r ∧ f r ≤ r) {u : ℕ} (hu : 0 < u) :
    weight S f (loss S f u) ∣ u ∧
    loss S f u ∣ ∏ r ∈ forced S f (loss S f u), f r ∧
    loss S f u ≤ weight S f (loss S f u) := by
  have hg : S.lcm f ≠ 0 := lcm_ne_zero_iff.mpr fun r hr => (hf r hr).1.ne'
  have hk : kept S f u ∣ S.lcm f :=
    lcm_dvd fun _ hr => dvd_lcm (mem_filter.mp hr).1
  have hb : 0 < loss S f u :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) hk)
      (Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hg))
  have eq : S.lcm f / loss S f u = kept S f u := by
    apply Nat.div_eq_of_eq_mul_left hb
    exact (Nat.mul_div_cancel' hk).symm
  let A := forced S f (loss S f u)
  have sub : A ⊆ S := filter_subset _ _
  have subu : A ⊆ u.primeFactors := by
    intro r hr
    refine Nat.mem_primeFactors.mpr ⟨hp r (sub hr), ?_, hu.ne'⟩
    by_contra hn
    apply (mem_filter.mp hr).2
    rw [eq]
    exact dvd_lcm (mem_filter.mpr ⟨sub hr, hn⟩)
  have hd : S.lcm f ∣ kept S f u * ∏ r ∈ A, f r := by
    apply Finset.lcm_dvd
    intro r hr
    by_cases he : f r ∣ S.lcm f / loss S f u
    · rw [eq] at he
      exact dvd_mul_of_dvd_left he _
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem f (mem_filter.mpr ⟨hr, he⟩)) _
  have hd' : loss S f u ∣ ∏ r ∈ A, f r := by
    apply (Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hg))).mp
    rw [loss, Nat.mul_div_cancel' hk]
    exact hd
  refine ⟨(prod_dvd_prod_of_subset A u.primeFactors id subu).trans
    (Nat.prod_primeFactors_dvd u), hd', ?_⟩
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr => (hf r (sub hr)).1.ne')) hd').trans
    (prod_le_prod fun r hr => (hf r (sub hr)).2)

/-- Distinct losses only cost the number of permitted divisors, even when
there are many different omitted sets giving each one. -/
theorem harmonic_loss (hp : ∀ r ∈ S, Nat.Prime r)
    (hf : ∀ r ∈ S, 0 < f r ∧ f r ≤ r)
    {U : Finset ℕ} {X D : ℕ} (hD : D ≠ 0)
    (hU : ∀ u ∈ U, 0 < u ∧ u ≤ X ∧ loss S f u ∣ D) :
    ∑ u ∈ U, (loss S f u : ℚ) / u ≤
      (D.divisors.card : ℚ) * ∑ v ∈ Icc 1 X, (1 : ℚ) / v := by
  let w := weight S f
  let code := fun u => (loss S f u, u / w (loss S f u))
  let val := fun z : ℕ × ℕ => (1 : ℚ) / z.2
  have hw (u) (hu : u ∈ U) : w (loss S f u) ∣ u :=
    (forced_bound S f hp hf (hU u hu).1).1
  have hv (u) (hu : u ∈ U) : 0 < u / w (loss S f u) :=
    Nat.div_pos (Nat.le_of_dvd (hU u hu).1 (hw u hu))
      (Nat.pos_of_dvd_of_pos (hw u hu) (hU u hu).1)
  have decode (u) (hu : u ∈ U) : w (code u).1 * (code u).2 = u :=
    Nat.mul_div_cancel' (hw u hu)
  have inj : Set.InjOn code U := by
    intro u hu v hv' h
    exact (decode u hu).symm.trans (by rw [h, decode v hv'])
  have sub : U.image code ⊆ D.divisors ×ˢ Icc 1 X := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(hU u hu).2.2, hD⟩,
      mem_Icc.mpr ⟨hv u hu, (Nat.div_le_self u _).trans (hU u hu).2.1⟩⟩
  calc
    _ ≤ ∑ u ∈ U, val (code u) := by
      refine sum_le_sum fun u hu => ?_
      have ha := (hU u hu).1
      have hb := hv u hu
      change (loss S f u : ℚ) / u ≤ 1 / (↑(u / w (loss S f u)) : ℚ)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Nat.cast_mul,
        Nat.cast_le]
      exact (Nat.mul_le_mul_right _ (forced_bound S f hp hf ha).2.2).trans
        (decode u hu).le
    _ = ∑ z ∈ U.image code, val z := (sum_image inj).symm
    _ ≤ ∑ z ∈ D.divisors ×ˢ Icc 1 X, val z :=
      sum_le_sum_of_subset_of_nonneg sub fun z _ _ => by unfold val; positivity
    _ = _ := by rw [sum_product]; simp [val]


/-- The common divisor budget uses only orders at primes up to X. -/
def budget (X : ℕ) := Nat.gcd (S.lcm f) (∏ r ∈ S.filter (· ≤ X), f r)

theorem loss_dvd_budget (hp : ∀ r ∈ S, Nat.Prime r)
    (hf : ∀ r ∈ S, 0 < f r ∧ f r ≤ r) {X u : ℕ} (hu : 0 < u) (hx : u ≤ X) :
    loss S f u ∣ budget S f X := by
  have hd := forced_bound S f hp hf hu
  refine Nat.dvd_gcd (Nat.div_dvd_of_dvd (show kept S f u ∣ S.lcm f from
    Finset.lcm_dvd fun _ hr => dvd_lcm (mem_filter.mp hr).1)) ?_
  apply hd.2.1.trans
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  exact mem_filter.mpr ⟨(mem_filter.mp hr).1,
    (Nat.le_of_dvd hu ((dvd_prod_of_mem (fun x => x) hr).trans hd.1)).trans hx⟩

/-- Uniformly in the set of omissions and with no restriction on the number
of prime factors of the original conductor. -/
theorem harmonic_budget (hp : ∀ r ∈ S, Nat.Prime r)
    (hf : ∀ r ∈ S, 0 < f r ∧ f r ≤ r) (X : ℕ) :
    ∑ u ∈ Icc 1 X, (loss S f u : ℚ) / u ≤
      ((budget S f X).divisors.card : ℚ) * ∑ v ∈ Icc 1 X, (1 : ℚ) / v := by
  have hg : S.lcm f ≠ 0 := lcm_ne_zero_iff.mpr fun r hr => (hf r hr).1.ne'
  refine harmonic_loss S f hp hf (Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _
    (Nat.pos_of_ne_zero hg))) ?_
  intro u hu
  obtain ⟨ha, hb⟩ := mem_Icc.mp hu
  exact ⟨ha, hb, loss_dvd_budget S f hp hf ha hb⟩

end Yamamura.Research.OmittedOrders
