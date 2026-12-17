module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Matching binary valuation rows at distinct split primes

A row has one bit per conjugate. A function orthogonal to every row with a
nontrivial stabilizer kills nonsplit primes. The output on a split prime
belongs to the same space as the input, so a whole prime costs only one
copy of that space in Hall's inequality.
-/

@[expose] public section
namespace Yamamura.Research.BinarySplitRows

open Finset
variable {G I P : Type*} [CommGroup G] [Fintype G] [Fintype I]

def Periodic (b : G → ZMod 2) : Prop :=
  ∃ u : G, u ≠ 1 ∧ ∀ g : G, b (g * u) = b g

def Mask (x : G → ZMod 2) : Prop :=
  ∀ b : G → ZMod 2, Periodic b → ∑ g, x g * b g = 0

def fibre (a x : G → ZMod 2) (t : G) : ZMod 2 :=
  ∑ g, x g * a (t * g⁻¹)

theorem kill_periodic {a x : G → ZMod 2} (hx : Mask x) (ha : Periodic a) :
    fibre a x = 0 := by
  obtain ⟨u, hu, h⟩ := ha
  funext t
  apply hx (fun g => a (t * g⁻¹))
  refine ⟨u⁻¹, inv_ne_one.mpr hu, fun g => ?_⟩
  simpa only [mul_inv_rev, inv_inv, mul_comm u, mul_assoc] using h (t * g⁻¹)

theorem fibre_mask (a : G → ZMod 2) {x : G → ZMod 2} (hx : Mask x) :
    Mask (fibre a x) := by
  intro b hb
  obtain ⟨u, hu, h⟩ := hb
  simp only [fibre, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  apply hx (fun g => ∑ t, a (t * g⁻¹) * b t)
  refine ⟨u, hu, fun g => ?_⟩
  symm
  apply Fintype.sum_equiv (Equiv.mulRight u)
  intro t
  simp only [Equiv.coe_mulRight, h, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

def rows (a : I → P → G → ZMod 2) (x : I → G → ZMod 2) (p : P) (t : G) : ZMod 2 :=
  ∑ i, fibre (a i p) (x i) t

theorem rows_mask (a : I → P → G → ZMod 2) {x : I → G → ZMod 2}
    (hx : ∀ i, Mask (x i)) (p : P) : Mask (rows a x p) := by
  intro b hb
  simp only [rows, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => fibre_mask (a i p) (hx i) b hb

/-- If every nonzero choice of masks gives an odd entry, there are distinct
primes for the columns, each with an aperiodic row. No diagonalization
of a group algebra in characteristic two is required. -/
theorem split_matching [Fintype P] (a : I → P → G → ZMod 2)
    (hne : ∃ x : G → ZMod 2, Mask x ∧ x ≠ 0)
    (hdetect : ∀ x : I → G → ZMod 2, (∀ i, Mask (x i)) →
      rows a x = 0 → x = 0) :
    ∃ f : I → P, Function.Injective f ∧ ∀ i, ¬ Periodic (a i (f i)) := by
  classical
  let W := {x : G → ZMod 2 // Mask x}
  let z : W := ⟨0, by intro b _; simp⟩
  let _ : Fintype W := Fintype.ofFinite W
  have hw : 1 < Fintype.card W := by
    obtain ⟨x, hx, hn⟩ := hne
    exact Fintype.one_lt_card_iff_nontrivial.mpr
      ⟨⟨⟨x, hx⟩, z, fun he => hn (congrArg Subtype.val he)⟩⟩
  let N (i : I) := Finset.univ.filter fun p : P => ¬ Periodic (a i p)
  suffices h : ∀ s : Finset I, s.card ≤ (s.biUnion N).card by
    obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp h
    exact ⟨f, hf, fun i => (Finset.mem_filter.mp (hm i)).2⟩
  intro s
  let ext (x : ↥s → W) (i : I) : W := if h : i ∈ s then x ⟨i, h⟩ else z
  let raw (x : ↥s → W) (i : I) := (ext x i).val
  let encode (x : ↥s → W) (p : ↥(s.biUnion N)) : W :=
    ⟨rows a (raw x) p.val, rows_mask a (fun i => (ext x i).property) p.val⟩
  have outside (x : ↥s → W) (p : P) (hp : p ∉ s.biUnion N) :
      rows a (raw x) p = 0 := by
    funext t
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · have hper : Periodic (a i p) := by
        by_contra h
        exact hp (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨mem_univ _, h⟩⟩)
      exact congrFun (kill_periodic (ext x i).property hper) t
    · simp [raw, ext, hi, z, fibre]
  have inj : Function.Injective encode := by
    intro x y he
    have eq : rows a (raw x) = rows a (raw y) := by
      funext p
      by_cases hp : p ∈ s.biUnion N
      · exact congrArg Subtype.val (congrFun he ⟨p, hp⟩)
      · rw [outside x p hp, outside y p hp]
    have hz : raw x - raw y = 0 := by
      apply hdetect
      · intro i b hb
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (((ext x i).property b hb).trans ((ext y i).property b hb).symm)
      · funext p t
        simpa only [rows, fibre, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
          using sub_eq_zero.mpr (congrFun (congrFun eq p) t)
    funext i
    apply Subtype.ext
    simpa only [raw, ext, dite_eq_left i.property] using congrFun (sub_eq_zero.mp hz) i.val
  have bound := Fintype.card_le_of_injective encode inj
  rwa [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Nat.pow_le_pow_iff_right hw] at bound

/-- Restricting to constant coefficients on each Galois orbit recovers
the valuation of a product of rational norms at a split prime. -/
theorem norm_detection (a : I → P → G → ZMod 2)
    (hinj : ∀ x : I → G → ZMod 2, rows a x = 0 → x = 0)
    (u : I → ZMod 2) (hu : u ≠ 0) :
    ∃ p, ∑ i, u i * ∑ g, a i p g ≠ 0 := by
  by_contra! h
  have he : rows a (fun i _ => u i) = 0 := by
    funext p t
    change ∑ i, fibre (a i p) (fun _ => u i) t = 0
    rw [← h p]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft t)) _ _ (fun _ => rfl)
  exact hu (funext fun i => congrFun (congrFun (hinj _ he) i) 1)

open TruncatedLogConductorProduct

/-- At a square discriminant, a detected split row in each selected column
requires a second odd label at the same prime. Labels may be distinct
places of a single conductor. The decomposition of the rational valuation
and the detection condition are explicit hypotheses. -/
theorem companions [Nontrivial G] {J : Type*} [Fintype J]
    {m : ℕ} (hm : Odd m) (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (v : ↥S → J → ZMod 2) (label : I → G → J)
    (hsum : ∀ p : ↥S, ∑ j, v p j =
      ((conductorProduct (m ^ 2)).natAbs.factorization p.val : ZMod 2))
    (hne : ∃ x : G → ZMod 2, Mask x ∧ x ≠ 0)
    (hdetect : ∀ x : I → G → ZMod 2, (∀ i, Mask (x i)) →
      rows (fun i p g => v p (label i g)) x = 0 → x = 0)
    (hsq : IsSquare (truncatedLog (m ^ 2)).discr) :
    ∃ f : I → ℕ, Function.Injective f ∧ ∀ i, (f i).Prime ∧
      ∃ h : f i ∈ S, ∃ g j, label i g ≠ j ∧
        v ⟨f i, h⟩ (label i g) ≠ 0 ∧ v ⟨f i, h⟩ j ≠ 0 := by
  classical
  obtain ⟨f, hf, ha⟩ := split_matching (fun i p g => v p (label i g)) hne hdetect
  refine ⟨fun i => (f i).val, Subtype.val_injective.comp hf, fun i =>
    ⟨hp _ (f i).property, (f i).property, ?_⟩⟩
  have he : Even ((conductorProduct (m ^ 2)).natAbs.factorization (f i).val) :=
    Nat.not_odd_iff_even.mp fun ho =>
      discr_not_isSquare_of_odd_conductorProduct (pow_two m) hm ho hsq
  have hz : ∑ j, v (f i) j = 0 := by
    rw [hsum]
    obtain ⟨r, hr⟩ := he
    rw [hr, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hn : ∃ g, v (f i) (label i g) ≠ 0 := by
    by_contra! hall
    obtain ⟨u, hu⟩ := exists_ne (1 : G)
    exact ha i ⟨u, hu, fun g => (hall _).trans (hall _).symm⟩
  obtain ⟨g, hg⟩ := hn
  refine ⟨g, ?_⟩
  by_contra! h
  rw [Finset.sum_eq_single (label i g) (fun j _ hj => h j (Ne.symm hj) hg)
    (by simp)] at hz
  exact hg hz

end Yamamura.Research.BinarySplitRows
