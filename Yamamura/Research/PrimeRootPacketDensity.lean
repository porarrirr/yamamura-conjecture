module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Yamamura.Research.PrimeRootPacketDensity

def fiber {α β : Type*} [Fintype α] [DecidableEq β] (g : α → β) (a : β) :
    Finset α := Finset.univ.filter (fun x => g x = a)

theorem fiber_transport {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (e : α ≃ α) (a b : β)
    (h : ∀ x, g x = a ↔ g (e x) = b) :
    (fiber g a).card = (fiber g b).card := by
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    have hx' : g x = a := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h x).mp hx'⟩
  · intro x _ y _ he
    exact e.injective he
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have hy' : g y = b := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h _).mpr (by simpa using hy')⟩

theorem four_phase_count {α : Type*} [Fintype α] (g : α → Bool × Bool)
    (N C : α ≃ α)
    (hn : ∀ x, (g (N x)).1 = !(g x).1 ∧ (g (N x)).2 = (g x).2)
    (hc : ∀ x, (g (C x)).2 = !(g x).2) :
    (fiber g (false,false)).card = (fiber g (true,false)).card ∧
    (fiber g (false,true)).card = (fiber g (true,true)).card ∧
    (fiber (fun x => (g x).2) false).card =
      (fiber (fun x => (g x).2) true).card := by
  constructor
  · apply fiber_transport g N
    intro x
    rw [Prod.ext_iff, Prod.ext_iff, (hn x).1, (hn x).2]
    cases (g x).1 <;> simp
  constructor
  · apply fiber_transport g N
    intro x
    rw [Prod.ext_iff, Prod.ext_iff, (hn x).1, (hn x).2]
    cases (g x).1 <;> simp
  · apply fiber_transport (fun x => (g x).2) C
    intro x
    simp only [hc x]
    cases (g x).2 <;> simp

def unit_crt_forward {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits

def compatiblePair {α : Type*} [Fintype α] [DecidableEq α] (z : α) :
    Finset (α × α) :=
  ((Finset.univ.erase z).product Finset.univ).filter (fun ab => ab.2 ≠ z ∧ ab.2 ≠ ab.1)

theorem rank_two_count {α : Type*} [Fintype α] [DecidableEq α] (z : α) :
    (compatiblePair z).card = (Fintype.card α - 1) * (Fintype.card α - 2) := by
  classical
  have eqF : compatiblePair z =
      (Finset.univ.erase z).biUnion (fun a : α =>
        ({a} : Finset α).product ((Finset.univ.erase z).erase a)) := by
    ext ab
    constructor
    · intro hab
      obtain ⟨hm, hz, ha⟩ := Finset.mem_filter.mp hab
      have h₀ := (Finset.mem_product.mp hm).1
      refine Finset.mem_biUnion.mpr ⟨ab.1, h₀, Finset.mem_product.mpr ⟨by simp, ?_⟩⟩
      exact Finset.mem_erase.mpr ⟨ha, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩⟩
    · intro hab
      obtain ⟨a, ha, hab⟩ := Finset.mem_biUnion.mp hab
      have h := Finset.mem_product.mp hab
      have he : ab.1 = a := Finset.mem_singleton.mp h.1
      obtain ⟨hh, hg⟩ := Finset.mem_erase.mp h.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by simpa only [he] using ha, Finset.mem_univ _⟩, ?_⟩
      exact ⟨(Finset.mem_erase.mp hg).1, by simpa [he]⟩
  rw [eqF, Finset.card_biUnion]
  · calc
      (∑ a ∈ Finset.univ.erase z,
          (({a} : Finset α).product ((Finset.univ.erase z).erase a)).card) =
          (∑ _a ∈ Finset.univ.erase z, (Fintype.card α - 2)) := by
        apply Finset.sum_congr rfl
        intro a ha
        change (({a} : Finset α) ×ˢ ((Finset.univ.erase z).erase a)).card = _
        rw [Finset.card_product, Finset.card_singleton, one_mul,
          Finset.card_erase_of_mem ha, Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ, Nat.sub_sub]
      _ = _ := by simp
  · intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro q hqa hqb
    have eq1 := (Finset.mem_singleton.mp (Finset.mem_product.mp hqa).1)
    have eq2 := (Finset.mem_singleton.mp (Finset.mem_product.mp hqb).1)
    exact hab (eq1.symm.trans eq2)

theorem rank_two_binary_columns (r : ℕ) :
    (compatiblePair (fun _ : Fin r => false)).card = (2 ^ r - 1) * (2 ^ r - 2) := by
  rw [rank_two_count]
  simp

theorem rank_of_two_observations {P : Type*} (L₁ L₂ : (P → ZMod 2) → ZMod 2)
    (A J : P → ZMod 2)
    (h10 : L₁ A = 1) (h00 : L₁ J = 0)
    (h01 : L₂ A = 0) (h11 : L₂ J = 1)
    (lin₁ : ∀ a b : ZMod 2, L₁ (fun p => a * A p + b * J p) = a * L₁ A + b * L₁ J)
    (lin₂ : ∀ a b : ZMod 2, L₂ (fun p => a * A p + b * J p) = a * L₂ A + b * L₂ J)
    (zero₁ : L₁ (fun _ => 0) = 0) (zero₂ : L₂ (fun _ => 0) = 0)
    (a b : ZMod 2) (hz : ∀ p, a * A p + b * J p = 0) :
    a = 0 ∧ b = 0 := by
  have he : (fun p => a * A p + b * J p) = (fun _ => 0) := funext hz
  constructor
  · simpa [he, h10, h00, zero₁] using (lin₁ a b).symm
  · simpa [he, h01, h11, zero₂] using (lin₂ a b).symm

theorem two_observed_rows_641 :
    (49895 : ZMod 159179)^79589 = 1 ∧
    (38379 : ZMod 159179)^79589 = -1 ∧
    (77470 : ZMod 169259)^84629 = -1 ∧
    (124578 : ZMod 169259)^84629 = 1 := by
  repeat' constructor <;> reduce_mod_char

theorem fixed_cofactor_observations :
    (22598 : ZMod 81899)^40949 = 1 ∧
    (56882 : ZMod 81899)^40949 = -1 ∧
    (53106 : ZMod 89459)^44729 = -1 ∧
    (29487 : ZMod 89459)^44729 = 1 ∧
    (67074 : ZMod 81899)^40949 = -1 ∧
    (6535 : ZMod 81899)^40949 = 1 ∧
    (78107 : ZMod 86939)^43469 = 1 ∧
    (17323 : ZMod 86939)^43469 = -1 := by
  repeat' constructor <;> reduce_mod_char

theorem packet_arithmetic_641 :
    (-2 : ZMod 159179)^641 - 1 = -3 * 49895 ∧
    (-2 : ZMod 159179)^410881 - 1 = -3 * 38379 ∧
    (-2 : ZMod 169259)^641 - 1 = -3 * 77470 ∧
    (-2 : ZMod 169259)^410881 - 1 = -3 * 124578 := by
  repeat' constructor <;> reduce_mod_char

theorem q3_anchor_arithmetic :
    6 * (2^17 : ℕ) ≤ 4 * (3*149)^2 ∧ 4 * (3*149)^2 < 7 * 2^17 ∧
    6 * (2^17 : ℕ) ≤ 4 * (5*89)^2 ∧ 4 * (5*89)^2 < 7 * 2^17 ∧
    6 * (2^18 : ℕ) ≤ 4 * 641^2 ∧ 4 * 641^2 < 7 * 2^18 := by decide

theorem residual_rescue : (11518 : ZMod 1285619)^642809 = -1 := by
  reduce_mod_char

end Yamamura.Research.PrimeRootPacketDensity
