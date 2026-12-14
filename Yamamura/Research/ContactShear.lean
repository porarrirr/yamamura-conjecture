module

public import Yamamura.Research.ContactLayout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! The parent, child and value sites of a harmonic contact tensor.
A free change of basis at the last site forgets the two origins. -/
@[expose] public section
namespace Yamamura.Research.ContactShear

open ContactLayout
variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [CommRing K]

abbrev Index (I J : Type) := I × J × Fin 3

noncomputable def sites (I J : Type) : Layout (Fin 3) (Index I J) :=
  (Layout.atom 0 I).prod ((Layout.atom 1 J).prod (Layout.atom 2 (Fin 3)))

def contact (parent : J → I) (a : I → K) (b : J → K) (x : Index I J) : K :=
  if x.1 = parent x.2.1 then
    if x.2.2 = 0 then 1 else if x.2.2 = 1 then a x.1 else b x.2.1
  else 0

private def shear (u v : K) (i j : Fin 3) : K :=
  if i = j then 1 else if i = 0 then (if j = 1 then u else v) else 0

/-- The kernel is a pure product of two identities and a triangular shear. -/
theorem translate (parent : J → I) (a : I → K) (b : J → K) (u v : K) :
    (sites I J).Res (contact parent a b) (sites I J)
      (contact parent (fun i => a i + u) (fun j => b j + v)) := by
  let f : Fin 3 → Index I J × Index I J → K := fun s z =>
    if s = 0 then (if z.1.1 = z.2.1 then 1 else 0)
    else if s = 1 then (if z.1.2.1 = z.2.2.1 then 1 else 0)
    else shear u v z.1.2.2 z.2.2.2
  rw [Layout.res_iff]
  refine ⟨fun z => ∏ s, f s z, ⟨Finset.univ, 1, f, ?_, fun z => (one_mul _).symm⟩, ?_⟩
  · intro s x y h
    fin_cases s
    · simp [f, h.1.1 rfl, h.2.1 rfl]
    · simp [f, h.1.2.1 rfl, h.2.2.1 rfl]
    · simp [f, h.1.2.2 rfl, h.2.2.2 rfl]
  · rintro ⟨i,j,k⟩
    simp only [Fintype.sum_prod_type, Fin.prod_univ_three, f]
    simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_false, ite_true, ite_mul, zero_mul, one_mul,
      mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    fin_cases k <;> by_cases h : i = parent j <;>
      simp [Fin.sum_univ_three, contact, shear, h, add_comm]

/-- In particular any restriction-monotone real or ordered measurement is
blind to independent translations, including the actual common shift. -/
theorem invariant {α : Type} [PartialOrder α] (H : (Index I J → K) → α)
    (mono : ∀ T U, (sites I J).Res T (sites I J) U → H U ≤ H T)
    (parent : J → I) (a : I → K) (b : J → K) (u v : K) :
    H (contact parent (fun i => a i + u) (fun j => b j + v)) =
      H (contact parent a b) := by
  apply le_antisymm (mono _ _ (translate parent a b u v))
  apply mono
  simpa only [add_neg_cancel_right] using
    translate parent (fun i => a i + u) (fun j => b j + v) (-u) (-v)

end Yamamura.Research.ContactShear
