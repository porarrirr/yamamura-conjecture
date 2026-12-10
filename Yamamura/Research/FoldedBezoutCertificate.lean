import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Yamamura.Research.FoldedBezoutCertificate

open Polynomial

private theorem monic_base_change {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) (g : R[X]) :
    (f.map φ).resultant (g.map φ) = φ (f.resultant g) := by
  have hn : (g.map φ).natDegree ≤ g.natDegree := natDegree_map_le
  have hm : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  have he : (f.map φ).coeff (f.map φ).natDegree = 1 := (hf.map φ).coeff_natDegree
  have H := resultant_add_right_deg (f.map φ) (g.map φ)
    (f.map φ).natDegree (g.map φ).natDegree (g.natDegree - (g.map φ).natDegree) le_rfl
  rw [Nat.add_sub_of_le hn, he, one_pow, one_mul] at H
  rw [← H, hm, resultant_map_map]

/-- A Bézout identity for any representative of the fold suffices.
The residue ring is not assumed to be a field. -/
theorem coprime_resultant_of_folded_bezout {m : ℕ} [Nontrivial (ZMod m)]
    {f g : ℤ[X]} (hf : f.Monic) (a u v : (ZMod m)[X])
    (hfold : f.map (Int.castRingHom (ZMod m)) ∣
      g.map (Int.castRingHom (ZMod m)) - a)
    (hc : u*f.map (Int.castRingHom (ZMod m)) + v*a = 1) :
    IsCoprime (m : ℤ) (f.resultant g) := by
  let φ := Int.castRingHom (ZMod m)
  obtain ⟨q, hq⟩ := hfold
  have hg : g.map φ = a + f.map φ * q := by
    linear_combination hq
  have H : IsCoprime (f.map φ) (g.map φ) := by
    refine ⟨u-v*q,v,?_⟩
    rw [hg, ← hc]
    ring
  have hunit := (isUnit_resultant_iff_isCoprime (hf.map φ)).mpr H
  rw [monic_base_change φ hf g] at hunit
  exact (ZMod.isUnit_intCast_iff_isCoprime (f.resultant g) m).mp hunit

/-- An inverse checked by monic remainder gives the Bézout identity in the
direction needed by the determinant certificate. -/
theorem bezout_of_inverse_remainder {R : Type*} [CommRing R] (f a v : R[X])
    (h : (v*a) %ₘ f = 1) :
    ∃ u, u*f+v*a=1 := by
  refine ⟨-((v*a) /ₘ f),?_⟩
  have H := modByMonic_add_div (v*a) f
  rw [h] at H
  linear_combination -H

/-- Folding by a monic multiple of the conductor preserves the unit test.
Only the small inverse needs to be supplied as a numeric witness. -/
theorem coprime_resultant_of_folded_inverse {m : ℕ} [Nontrivial (ZMod m)]
    {f g : ℤ[X]} (hf : f.Monic) (fold v : (ZMod m)[X])
    (hdiv : f.map (Int.castRingHom (ZMod m)) ∣ fold)
    (h : (v * (g.map (Int.castRingHom (ZMod m)) %ₘ fold)) %ₘ
      f.map (Int.castRingHom (ZMod m)) = 1) :
    IsCoprime (m : ℤ) (f.resultant g) := by
  let φ := Int.castRingHom (ZMod m)
  obtain ⟨u, hu⟩ := bezout_of_inverse_remainder (f.map φ) (g.map φ %ₘ fold) v h
  have hfold : f.map φ ∣ g.map φ - g.map φ %ₘ fold := by
    have he : g.map φ - g.map φ %ₘ fold = fold * (g.map φ /ₘ fold) := by
      linear_combination -(modByMonic_add_div (g.map φ) fold)
    rw [he]
    exact dvd_trans hdiv (dvd_mul_right _ _)
  exact coprime_resultant_of_folded_bezout hf _ u v hfold hu


/-- The polynomial used by the complete conductor-243 replay. -/
noncomputable def conductor243 {R : Type*} [CommRing R] : R[X] :=
    X^162+(X^81+1)

theorem conductor243_monic : (conductor243 : ℤ[X]).Monic := by
  unfold conductor243
  apply monic_X_pow_add
  exact (degree_add_le _ _).trans_lt (by simp; decide)

theorem conductor243_dvd_fold {R : Type*} [CommRing R] :
    (conductor243 : R[X]) ∣ X^243-1 := by
  refine ⟨X^81-1,?_⟩
  unfold conductor243
  rw [show (X:R[X])^243 = (X^81)^3 by rw [← pow_mul],
    show (X:R[X])^162 = (X^81)^2 by rw [← pow_mul]]
  ring

/-- A checked inverse in the complete unsplit 243 quotient proves the
needed integer unit gcd. This does not assert existence of the inverse. -/
theorem conductor243_gcd_of_inverse {m : ℕ} [Nontrivial (ZMod m)]
    (g : ℤ[X]) (v : (ZMod m)[X])
    (h : (v * ((g.map (Int.castRingHom (ZMod m))) %ₘ (X^243-1))) %ₘ
      conductor243 = 1) :
    Int.gcd (m : ℤ) ((conductor243 : ℤ[X]).resultant g) = 1 := by
  rw [← Int.isCoprime_iff_gcd_eq_one]
  have hm : (conductor243 : ℤ[X]).map (Int.castRingHom (ZMod m)) =
      (conductor243 : (ZMod m)[X]) := by simp [conductor243]
  exact coprime_resultant_of_folded_inverse conductor243_monic (X^243-1) v
    (by rw [hm]; exact conductor243_dvd_fold) (by rw [hm]; exact h)

/-- A shared root makes the illustrative nonunit input over F_7
impossible to certify by a Bézout identity. -/
theorem rejected_inverse_control :
    ¬ IsCoprime ((X : (ZMod 7)[X])^2+X+1) (C 6*X+C 2) := by
  rintro ⟨u,v,e⟩
  have hf : eval 2 ((X : (ZMod 7)[X])^2+X+1)=0 := by simp; decide
  have hg : eval 2 ((C 6*X+C 2) : (ZMod 7)[X])=0 := by simp; decide
  have H := congrArg (eval (2 : ZMod 7)) e
  simp only [eval_add, eval_mul, eval_one, hf, hg, mul_zero, add_zero] at H
  exact (by decide : (0 : ZMod 7) ≠ 1) H

end Yamamura.Research.FoldedBezoutCertificate
