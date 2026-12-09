module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.FinCases

/-! Lift an odd permutation through a field extension without using a
discriminant. A nonsplit quadratic with split complement gives a transposition. -/

public noncomputable section

open Polynomial
open scoped Classical

namespace Yamamura.Research.StructuralOdd

/-- The action of the abstract Galois group on the roots in its splitting field. -/
def globalAction {K : Type*} [Field K] (f : K[X]) :
    f.Gal →* Equiv.Perm (f.rootSet f.SplittingField) := by
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  exact Gal.galActionHom f f.SplittingField

/-- The exact local permutation is a relabeling of the restriction to the
original splitting field. Normality of the larger field over the smaller
base is not needed. -/
theorem permCongr_restrict {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    (f : K[X]) [Fact ((f.map (algebraMap K E)).Splits)]
    [Fact (((f.map (algebraMap K L)).map (algebraMap L E)).Splits)]
    (σ : E ≃ₐ[L] E) :
    ∃ e : f.rootSet f.SplittingField ≃ (f.map (algebraMap K L)).rootSet E,
      e.permCongr (globalAction f (Gal.restrict f E (σ.restrictScalars K))) =
        Gal.galActionHom (f.map (algebraMap K L)) E
          (Gal.restrict (f.map (algebraMap K L)) E σ) := by
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  let e₀ := Gal.rootsEquivRoots f f.SplittingField E
  let e₁ : f.rootSet E ≃ (f.map (algebraMap K L)).rootSet E :=
    Equiv.subtypeEquivRight (fun x => by rw [rootSet_map (T:=L) (R:=E) f])
  let e := e₀.trans e₁
  let g := Gal.restrict f E (σ.restrictScalars K)
  refine ⟨e, ?_⟩
  ext x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have h := Gal.smul_rootsEquivRoots f f.SplittingField E g y
  have hv := congrArg Subtype.val h
  have hl := Gal.galActionHom_restrict (p:=f) (E:=E) (σ.restrictScalars K) (e₀ y)
  have hr := Gal.galActionHom_restrict (p:=f.map (algebraMap K L)) (E:=E) σ (e y)
  change (((e₀ (g • y) : f.rootSet E) : E)) = _
  change ((g • e₀ y : f.rootSet E) : E) = (e₀ (g • y) : E) at hv
  rw [← hv, hr]
  exact hl

/-- A transposition in a splitting tower gives an odd permutation on the
original roots. -/
theorem exists_swap_of_tower_swap {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    (f : K[X]) [Fact ((f.map (algebraMap K E)).Splits)]
    [Fact (((f.map (algebraMap K L)).map (algebraMap L E)).Splits)]
    (σ : E ≃ₐ[L] E)
    (hw : (Gal.galActionHom (f.map (algebraMap K L)) E
          (Gal.restrict (f.map (algebraMap K L)) E σ)).IsSwap) :
    ∃ g : f.Gal, (globalAction f g).IsSwap := by
  classical
  obtain ⟨e,h⟩ := permCongr_restrict f σ
  refine ⟨Gal.restrict f E (σ.restrictScalars K), ?_⟩
  obtain ⟨a,b,hab,he⟩ := hw
  refine ⟨e.symm a,e.symm b,fun h => hab (e.symm.injective h), ?_⟩
  apply e.permCongrHom.injective
  change e.permCongr _ = e.permCongr (Equiv.swap (e.symm a) (e.symm b))
  rw [h,he]
  ext x
  simp only [Equiv.permCongr_apply, Equiv.swap_apply_def, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp

/-- In the splitting field of an irreducible separable quadratic, the
nonidentity action swaps its two roots. Any roots from the already split
factor are fixed, so this acts as one transposition on the entire product. -/
theorem local_swap_of_quadratic_split_complement {L : Type*} [Field L]
    (q r : L[X]) (hr0 : r ≠ 0) (hqI : Irreducible q) (hqS : q.Separable)
    (hqD : q.natDegree = 2) (hrS : r.Splits) :
    let E := q.SplittingField
    ∃ σ : E ≃ₐ[L] E, ∃ a b : (q*r).rootSet E, a ≠ b ∧
      σ a = (b : E) ∧ σ b = (a : E) ∧
      ∀ x : (q*r).rootSet E, x ≠ a → x ≠ b → σ x = (x : E) := by
  classical
  let E := q.SplittingField
  let P := q*r
  have hP0 : P ≠ 0 := mul_ne_zero hqI.ne_zero hr0
  let e : Fin 2 ≃ q.rootSet E :=
    (Fintype.equivFinOfCardEq ((card_rootSet_eq_natDegree hqS (SplittingField.splits q)).trans hqD)).symm
  have hsub : q.rootSet E ⊆ P.rootSet E := by
    intro x hx
    rw [mem_rootSet_of_ne hqI.ne_zero] at hx
    rw [mem_rootSet_of_ne hP0, show P=q*r from rfl, map_mul, hx, zero_mul]
  let a : P.rootSet E := ⟨e 0,hsub (e 0).2⟩
  let b : P.rootSet E := ⟨e 1,hsub (e 1).2⟩
  have hab : a ≠ b := by
    intro h
    have hv : (a:E) = (b:E) := congrArg (fun x : P.rootSet E => (x:E)) h
    have he : e 0 = e 1 := Subtype.ext hv
    exact (by decide : (0:Fin 2) ≠ 1) (e.injective he)
  have hmin (x : q.rootSet E) := minpoly.eq_of_irreducible hqI ((mem_rootSet.mp x.2).2)
  obtain ⟨σ,hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit E).mp ((hmin (e 1)).symm.trans (hmin (e 0)))
  have hσa : σ a = (b:E) := hσ
  have hcases (x : E) (hx : x ∈ q.rootSet E) : x = (a:E) ∨ x = (b:E) := by
    let y : q.rootSet E := ⟨x,hx⟩
    obtain ⟨i,hi⟩ := e.surjective y
    fin_cases i
    · exact Or.inl (congrArg Subtype.val hi).symm
    · exact Or.inr (congrArg Subtype.val hi).symm
  have hbq : (b:E) ∈ q.rootSet E := (e 1).2
  have hσb : σ b = (a:E) := by
    rcases hcases _ (rootSet_mapsTo σ.toAlgHom hbq) with h|h
    · exact h
    · exact False.elim (hab (Subtype.ext (σ.injective (hσa.trans h.symm))))
  refine ⟨σ,a,b,hab,hσa,hσb,?_⟩
  intro x hxa hxb
  have hx0 := (mem_rootSet_of_ne hP0).mp x.2
  rw [show P=q*r from rfl, map_mul, mul_eq_zero] at hx0
  rcases hx0 with hxq|hxr
  · rcases hcases _ ((mem_rootSet_of_ne hqI.ne_zero).mpr hxq) with h|h
    · exact False.elim (hxa (Subtype.ext h))
    · exact False.elim (hxb (Subtype.ext h))
  · have hz := (mem_rootSet_of_ne hr0).mpr hxr
    have hsplit : (r.map (algebraMap L L)).Splits := by simpa using hrS
    rw [← hsplit.image_rootSet_algebraMap] at hz
    obtain ⟨z,_,hz⟩ := hz
    rw [← hz, σ.commutes]

/-- This also transfers an odd Frobenius permutation, not only a
transposition. The actual permutation on the roots is unchanged up to
relabeling. -/
theorem exists_odd_of_tower_odd {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    (f : K[X]) [Fact ((f.map (algebraMap K E)).Splits)]
    [Fact (((f.map (algebraMap K L)).map (algebraMap L E)).Splits)]
    (σ : E ≃ₐ[L] E)
    (hw : Equiv.Perm.sign (Gal.galActionHom (f.map (algebraMap K L)) E
          (Gal.restrict (f.map (algebraMap K L)) E σ)) = -1) :
    ∃ g : f.Gal, Equiv.Perm.sign (globalAction f g) = -1 := by
  classical
  obtain ⟨e,h⟩ := permCongr_restrict f σ
  exact ⟨_, (Equiv.Perm.sign_permCongr e _).symm.trans
    ((congrArg Equiv.Perm.sign h).trans hw)⟩

/-- After a base extension, a single nonsplit separable quadratic factor and
a split nonzero complement suffice for a global transposition. In the
local-prime application the base extension can split the unramified
factors without splitting the quadratic pair. -/
theorem exists_global_swap_of_quadratic_factor {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : K[X]) (q r : L[X]) (hw : f.map (algebraMap K L) = q*r)
    (hr0 : r ≠ 0) (hqI : Irreducible q) (hqS : q.Separable) (hqD : q.natDegree = 2)
    (hrS : r.Splits) :
    ∃ g : f.Gal, (globalAction f g).IsSwap := by
  classical
  let E := q.SplittingField
  let P := f.map (algebraMap K L)
  have hpE : (P.map (algebraMap L E)).Splits := by
    rw [show P = q*r from hw, Polynomial.map_mul]
    exact (SplittingField.splits q).mul (hrS.map _)
  have hfE : (f.map (algebraMap K E)).Splits := by
    rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map]
    exact hpE
  let _ : Fact ((f.map (algebraMap K E)).Splits) := ⟨hfE⟩
  let _ : Fact ((P.map (algebraMap L E)).Splits) := ⟨hpE⟩
  obtain ⟨σ,a,b,hab,ha,hb,hfix⟩ := local_swap_of_quadratic_split_complement q r hr0 hqI hqS hqD hrS
  let e : (q*r).rootSet E ≃ P.rootSet E :=
    Equiv.subtypeEquivRight (fun _ => by rw [show P=q*r from hw])
  let u := e a
  let v := e b
  have huv : u ≠ v := fun h => hab (e.injective h)
  apply exists_swap_of_tower_swap f σ
  refine ⟨u,v,huv,?_⟩
  ext x
  rw [Gal.galActionHom_restrict]
  by_cases hu : x=u
  · subst x
    rw [Equiv.swap_apply_left]
    exact ha
  · by_cases hv : x=v
    · subst x
      rw [Equiv.swap_apply_right]
      exact hb
    · rw [Equiv.swap_apply_of_ne_of_ne hu hv]
      exact hfix (e.symm x)
        (fun ha => hu (by simpa only [e.apply_symm_apply] using congrArg e ha))
        (fun hb => hv (by simpa only [e.apply_symm_apply] using congrArg e hb))

/-- An irreducible quadratic cannot acquire a root in an odd-degree
extension. This variant allows the split complement to be achieved only
after an odd-degree base change. -/
theorem irreducible_quadratic_map_of_odd_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (q : K[X])
    (hq : Irreducible q) (hd : q.natDegree = 2) (hodd : Odd (Module.finrank K L)) :
    Irreducible (q.map (algebraMap K L)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_map_eq_of_injective (algebraMap K L).injective, hd]; decide) ?_
  intro x hx
  change (q.map (algebraMap K L)).eval x = 0 at hx
  rw [eval_map_algebraMap] at hx
  have hm := congrArg natDegree (minpoly.Irreducible.eq_minpoly hq hx)
  rw [hd, natDegree_C_mul (leadingCoeff_ne_zero.mpr hq.ne_zero)] at hm
  have hdiv : 2 ∣ Module.finrank K L := hm ▸ minpoly.degree_dvd (Algebra.IsIntegral.isIntegral x)
  obtain ⟨a,ha⟩ := hdiv
  obtain ⟨b,hb⟩ := hodd
  omega

/-- A quadratic factor with a complement whose splitting field is
odd-degree already gives a transposition, whether or not the complement
splits over the starting field. -/
theorem exists_global_swap_of_odd_complement {K : Type*} [Field K]
    (q r : K[X]) (hr0 : r ≠ 0) (hqI : Irreducible q) (hqS : q.Separable)
    (hqD : q.natDegree = 2) (hodd : Odd (Module.finrank K r.SplittingField)) :
    ∃ g : (q*r).Gal, (globalAction (q*r) g).IsSwap := by
  let L := r.SplittingField
  let φ := algebraMap K L
  exact exists_global_swap_of_quadratic_factor (L:=L) (q*r) (q.map φ) (r.map φ)
    (Polynomial.map_mul φ) ((Polynomial.map_ne_zero_iff φ.injective).mpr hr0)
    (irreducible_quadratic_map_of_odd_finrank q hqI hqD hodd) hqS.map
    (by rw [natDegree_map_eq_of_injective φ.injective, hqD]) (SplittingField.splits r)

/-- A directly constructed odd element, together with alternating
containment, proves the symmetric Galois group. -/
theorem symm_of_alternating_and_odd {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable)
    (hA : alternatingGroup (f.rootSet f.SplittingField) ≤ (globalAction f).range)
    (hOdd : ∃ g : f.Gal, Equiv.Perm.sign (globalAction f g) = -1) :
    Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree)) := by
  classical
  let _ : Fact ((f.map (algebraMap K f.SplittingField)).Splits) := ⟨SplittingField.splits f⟩
  obtain ⟨g,hg⟩ := hOdd
  let G := globalAction f
  have htop : G.range = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ alternatingGroup (f.rootSet f.SplittingField)
    · exact hA hx
    · have hxs : Equiv.Perm.sign x = -1 := by
        apply Units.ext
        have hone : (↑(Equiv.Perm.sign x) : ℤ) ≠ 1 := by
          intro h
          exact hx (Equiv.Perm.mem_alternatingGroup.mpr (Units.ext h))
        exact (Int.isUnit_eq_one_or (Equiv.Perm.sign x).isUnit).resolve_left hone
      have hxa : x*(G g)⁻¹ ∈ alternatingGroup (f.rootSet f.SplittingField) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hxs, show Equiv.Perm.sign (G g) = -1 from hg]
        decide
      simpa using G.range.mul_mem (hA hxa) (show G g ∈ G.range from ⟨g,rfl⟩)
  let ee := MulEquiv.ofBijective G ⟨Gal.galActionHom_injective f f.SplittingField,
    MonoidHom.range_eq_top.mp htop⟩
  let e := Fintype.equivFinOfCardEq (card_rootSet_eq_natDegree hf (SplittingField.splits f))
  exact ⟨ee.trans e.permCongrHom⟩

theorem symm_of_alternating_and_swap {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable)
    (hA : alternatingGroup (f.rootSet f.SplittingField) ≤ (globalAction f).range)
    (hSwap : ∃ g : f.Gal, (globalAction f g).IsSwap) :
    Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree)) := by
  obtain ⟨g,a,b,hab,ha⟩ := hSwap
  exact symm_of_alternating_and_odd hf hA ⟨g,by rw [ha, Equiv.Perm.sign_swap hab]⟩

/-- For a separable irreducible polynomial of prime degree, a
transposition alone suffices: transitivity in prime degree implies
primitivity, and a primitive permutation group containing a swap is full. -/
theorem symm_of_prime_degree_and_swap {K : Type*} [Field K] {f : K[X]}
    (hf : f.Separable) (hi : Irreducible f) (hp : f.natDegree.Prime)
    (hSwap : ∃ g : f.Gal, (globalAction f g).IsSwap) :
    Nonempty (f.Gal ≃* Equiv.Perm (Fin f.natDegree)) := by
  classical
  let E := f.SplittingField
  let _ : Fact ((f.map (algebraMap K E)).Splits) := ⟨SplittingField.splits f⟩
  let G := globalAction f
  let _ : MulAction.IsPretransitive f.Gal (f.rootSet E) :=
    Gal.galAction_isPretransitive f E hi
  let _ : MulAction.IsPretransitive G.range (f.rootSet E) :=
    ⟨fun x y => by
      obtain ⟨g,hg⟩ := MulAction.exists_smul_eq f.Gal x y
      exact ⟨⟨G g,g,rfl⟩,hg⟩⟩
  have hcard : Fintype.card (f.rootSet E) = f.natDegree :=
    card_rootSet_eq_natDegree hf (SplittingField.splits f)
  have hprim : MulAction.IsPreprimitive G.range (f.rootSet E) :=
    MulAction.IsPreprimitive.of_prime_card (by rw [Nat.card_eq_fintype_card,hcard]; exact hp)
  obtain ⟨g,hg⟩ := hSwap
  have htop : G.range = ⊤ :=
    Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem hprim _ hg ⟨g,rfl⟩
  let e := Fintype.equivFinOfCardEq hcard
  let ee := MulEquiv.ofBijective G ⟨Gal.galActionHom_injective f E,
    MonoidHom.range_eq_top.mp htop⟩
  exact ⟨ee.trans e.permCongrHom⟩

/-- If a permutation exchanges two named points and some odd power fixes
each point outside that pair, the same power is exactly a transposition.
The hypothesis on the complement can be read from its reduction orbits. -/
theorem isSwap_pow_odd_of_fix_complement {α : Type*} (σ : Equiv.Perm α)
    {a b : α} (hab : a ≠ b) (ha : σ a = b) (hb : σ b = a)
    {m : ℕ} (hm : Odd m)
    (hfix : ∀ x : α, x ≠ a → x ≠ b → (σ^m) x = x) :
    (σ^m).IsSwap := by
  classical
  obtain ⟨k,hk⟩ := hm
  have htwo (j : ℕ) : ((σ^2)^j) a = a ∧ ((σ^2)^j) b = b := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ']
      simp only [Equiv.Perm.mul_apply, ih.1, ih.2]
      simp [pow_two, Equiv.Perm.mul_apply, ha, hb]
  have hm' : m = 1 + 2*k := by omega
  have hpa : (σ^m) a = b := by
    rw [hm', pow_add, pow_one, pow_mul, Equiv.Perm.mul_apply, (htwo k).1, ha]
  have hpb : (σ^m) b = a := by
    rw [hm', pow_add, pow_one, pow_mul, Equiv.Perm.mul_apply, (htwo k).2, hb]
  refine ⟨a,b,hab,?_⟩
  ext x
  by_cases hxa : x = a
  · subst x
    simpa using hpa
  by_cases hxb : x = b
  · subst x
    simpa [Equiv.swap_apply_right] using hpb
  rw [hfix x hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- A residue criterion for isolating a two-point exchange by an odd
power: every other point lies in a singleton residue fiber, and the odd
power fixes each such residue. No injectivity at the double fiber is used. -/
theorem isSwap_pow_odd_of_fixed_residues {α β : Type*} (σ : Equiv.Perm α)
    (red : α → β) {a b : α} (hab : a ≠ b) (ha : σ a = b) (hb : σ b = a)
    {m : ℕ} (hm : Odd m)
    (huniq : ∀ x y : α, x ≠ a → x ≠ b → red y = red x → y = x)
    (hred : ∀ x : α, x ≠ a → x ≠ b → red ((σ^m) x) = red x) :
    (σ^m).IsSwap :=
  isSwap_pow_odd_of_fix_complement σ hab ha hb hm
    fun x hxa hxb => huniq x _ hxa hxb (hred x hxa hxb)

end Yamamura.Research.StructuralOdd
