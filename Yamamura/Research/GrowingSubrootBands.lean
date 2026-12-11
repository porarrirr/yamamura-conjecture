module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

open scoped BigOperators

namespace Yamamura.Research.GrowingSubrootBands

theorem prime_finset_product_injective {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) {A B : Finset ℕ}
    (hA : A ⊆ P) (hB : B ⊆ P) (h : (∏ p ∈ A, p) = ∏ p ∈ B, p) :
    A = B := by
  have step : ∀ {S T : Finset ℕ}, S ⊆ P → T ⊆ P →
      (∏ p ∈ S, p) = (∏ p ∈ T, p) → S ⊆ T := by
    intro S T hS hT hst q hq
    have hqP : q.Prime := hp q (hS hq)
    have hd : q ∣ ∏ p ∈ T, p := hst ▸ Finset.dvd_prod_of_mem (fun p => p) hq
    obtain ⟨v, hv, hqv⟩ := (Nat.prime_iff.mp hqP).exists_mem_finset_dvd hd
    have he : q = v := (Nat.prime_dvd_prime_iff_eq hqP (hp v (hT hv))).mp hqv
    simpa [he] using hv
  exact Finset.Subset.antisymm (step hA hB h) (step hB hA h.symm)

theorem product_residue_packing {P R : Finset ℕ} {m t U : ℕ}
    (hp : ∀ p ∈ P, p.Prime) (hu : ∀ p ∈ P, p ≤ U)
    (hr : ∀ A ∈ P.powersetCard t, (∏ p ∈ A, p) % m ∈ R) :
    P.card.choose t ≤ R.card * (U ^ t / m + 1) := by
  let Q := Finset.range (U ^ t / m + 1)
  let box := fun A : Finset ℕ => ((∏ p ∈ A, p) % m, (∏ p ∈ A, p) / m)
  have hm : Set.MapsTo box ↑(P.powersetCard t) ↑(R.product Q) := by
    intro A hA
    have hA' : A ∈ P.powersetCard t := hA
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hA'
    have hprod : (∏ p ∈ A, p) ≤ U ^ t := calc
      (∏ p ∈ A, p) ≤ ∏ _ ∈ A, U := Finset.prod_le_prod fun p hpA => hu p (hsub hpA)
      _ = U ^ t := by simp [hcard]
    show box A ∈ R.product Q
    exact Finset.mem_product.mpr ⟨hr A hA',
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hprod))⟩
  have hi : Set.InjOn box ↑(P.powersetCard t) := by
    intro A hA B hB he
    have ha : A ∈ P.powersetCard t := hA
    have hb : B ∈ P.powersetCard t := hB
    apply prime_finset_product_injective hp
      (Finset.mem_powersetCard.mp ha).1 (Finset.mem_powersetCard.mp hb).1
    have hm' := congrArg Prod.fst he
    have hd := congrArg Prod.snd he
    change (∏ p ∈ A, p) % m = (∏ p ∈ B, p) % m at hm'
    change (∏ p ∈ A, p) / m = (∏ p ∈ B, p) / m at hd
    calc
      (∏ p ∈ A, p) = (∏ p ∈ A, p) % m + m * ((∏ p ∈ A, p) / m) :=
        (Nat.mod_add_div _ _).symm
      _ = (∏ p ∈ B, p) := by rw [hm', hd, Nat.mod_add_div]
  simpa [Q, Finset.card_powersetCard] using Finset.card_le_card_of_injOn box hm hi

theorem common_power_residue {G : Type*} [CommMonoid G] {ι : Type*}
    (A : Finset ι) (g : ι → G) (f : ℕ) (h : ∀ i ∈ A, g i ^ f = 1) :
    (∏ i ∈ A, g i) ^ f = 1 := by
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one h

theorem conductor_order_divides {G : Type*} [Monoid G] {g : G} {f : ℕ}
    (h : g ^ f = 1) : orderOf g ∣ f := orderOf_dvd_of_pow_eq_one h

theorem depth_two_pair_budget (b X q : ℕ)
    (h₁ : b * X ^ 2 ≤ q ^ 2) (h₂ : b ≤ q) :
    b * (q + 4 * X ^ 2) ≤ 5 * q ^ 2 := by
  have h₃ : b * q ≤ q ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right q h₂
  nlinarith

theorem deeper_pair_budget (b X q : ℕ) (hX : 0 < X)
    (h₁ : b * X ^ 3 ≤ q ^ 2) (h₂ : q ≤ X ^ 2) (h₃ : b ≤ 2 * X) :
    b * (q + 4 * X ^ 2) ≤ 6 * X * q := by
  have hm : b * X ^ 3 ≤ q * X ^ 2 := h₁.trans (by simpa [pow_two] using Nat.mul_le_mul_left q h₂)
  have hbx : b * X ^ 2 ≤ q * X := by
    exact Nat.le_of_mul_le_mul_right (by nlinarith : b * X ^ 2 * X ≤ q * X * X) hX
  have hbq := Nat.mul_le_mul_right q h₃
  nlinarith

theorem norm_projected_order {G H : Type*} [Monoid G] [Monoid H]
    (N : G →* H) {g : G} {n r : ℕ} (hn : g ^ n = 1) (hr : (N g) ^ r = 1) :
    orderOf (N g) ∣ n.gcd r := by
  apply Nat.dvd_gcd _ (orderOf_dvd_of_pow_eq_one hr)
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow, hn, map_one]

theorem even_degree_orbit_parity {ι : Type*} (I : Finset ι)
    (degree : ι → ℕ) (v : ι → ℤ)
    (heven : ∀ i ∈ I, (2 : ℤ) ∣ (degree i : ℤ)) :
    (2 : ℤ) ∣ ∑ i ∈ I, (degree i : ℤ) * v i := by
  exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_left (heven i hi) _

theorem wrong_band_control :
    43^8 ≤ 3500201^2 ∧ 3500201^2 < 2*43^8 := by decide

theorem lift_residue_controls :
    (1870 : ZMod (59^2)) ^ 841 = 1 ∧
    (1149 : ZMod (167^2)) ^ 6889 = 1 := by
  constructor <;> reduce_mod_char

end Yamamura.Research.GrowingSubrootBands
