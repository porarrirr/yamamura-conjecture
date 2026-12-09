module

public import Yamamura.Research.PadicIntegralExtension
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Multiset.Filter

public section
open Polynomial
open scoped Classical

namespace Yamamura.Research.PadicClusterNorm

private theorem norm_prod_map_le_pow {L : Type*} [NormedField L]
    (s : Multiset L) (a : L) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ x ∈ s, ‖a - x‖ ≤ r) :
    ‖(s.map (a - ·)).prod‖ ≤ r^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h x (Multiset.mem_cons_self _ _))
      (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))) (norm_nonneg _) hr

/-- A cluster of (k) roots counted with multiplicity cannot consist solely
of roots at distance at most (r) from the center if the monic value there
has norm larger than (r^k) and complementary distances are at most one.

This argument still works when the cluster roots have not been proved
distinct. For the depth-one p-adic case with (k=2), it isolates a root
not defined over the base field without a Taylor expansion. -/
theorem has_root_beyond_bound_of_large_eval
    {L : Type*} [NormedField L] {f : L[X]} (hm : f.Monic) (hs : f.Splits)
    (a : L) (P : L → Prop) [DecidablePred P] (k : ℕ)
    (hcount : (f.roots.filter P).card = k)
    (r : ℝ) (hr : 0 ≤ r)
    (houtside : ∀ x ∈ f.roots, ¬ P x → ‖a - x‖ ≤ 1)
    (hbig : r^k < ‖f.eval a‖) : ∃ x ∈ f.roots, P x ∧ r < ‖a - x‖ := by
  by_contra! hbad
  let u := f.roots.filter P
  let v := f.roots.filter fun x => ¬ P x
  have hsplit : u + v = f.roots := Multiset.filter_add_not P f.roots
  have h1 := norm_prod_map_le_pow u a r hr fun x hx => by
    exact hbad x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hx).2
  have h2 := norm_prod_map_le_pow v a 1 zero_le_one fun x hx => by
    exact houtside x (Multiset.mem_filter.mp hx).1 (Multiset.mem_filter.mp hx).2
  rw [show u.card = k from hcount] at h1
  rw [one_pow] at h2
  rw [hs.eval_eq_prod_roots_of_monic hm a, ← hsplit, Multiset.map_add,
    Multiset.prod_add, norm_mul] at hbig
  exact (not_lt_of_ge (by simpa only [mul_one] using mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg hr _))) hbig

/-- When the evaluation at the base center has valuation exactly one,
the double residue cluster contains a root outside the base field.
This uses the product of root distances, so it does not require separate
Taylor coefficients or an a priori separability proof. -/
theorem depth_one_double_cluster_has_nonbase_root
    (p : ℕ) [Fact (Nat.Prime p)] {L : Type*} [Field L] [Algebra ℚ_[p] L]
    [Algebra.IsAlgebraic ℚ_[p] L] (f : L[X]) (hm : f.Monic) (hs : f.Splits)
    (c : ℚ_[p])
    (hcount : (f.roots.filter (fun x =>
      spectralNorm ℚ_[p] L (algebraMap ℚ_[p] L c - x) < 1)).card = 2)
    (hint : ∀ x ∈ f.roots, spectralNorm ℚ_[p] L (algebraMap ℚ_[p] L c - x) ≤ 1)
    (hvalue : spectralNorm ℚ_[p] L (f.eval (algebraMap ℚ_[p] L c)) = (p : ℝ)⁻¹) :
    ∃ x ∈ f.roots, spectralNorm ℚ_[p] L (algebraMap ℚ_[p] L c - x) < 1 ∧
      x ∉ Set.range (algebraMap ℚ_[p] L) := by
  let : NormedField L := spectralNorm.normedField ℚ_[p] L
  let a : L := algebraMap ℚ_[p] L c
  let P (x : L) : Prop := spectralNorm ℚ_[p] L (a - x) < 1
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  have hrpos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans hp)
  have hrlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp
  have hbig : ((p : ℝ)⁻¹)^2 < ‖f.eval a‖ := by
    change ((p : ℝ)⁻¹)^2 < spectralNorm ℚ_[p] L (f.eval a)
    rw [show spectralNorm ℚ_[p] L (f.eval a) = (p : ℝ)⁻¹ from hvalue]
    nlinarith [mul_pos hrpos (sub_pos.mpr hrlt)]
  obtain ⟨x,hx,hP,hgt⟩ := has_root_beyond_bound_of_large_eval hm hs a P 2 hcount
    ((p : ℝ)⁻¹) hrpos.le (fun x hx _ => hint x hx) hbig
  refine ⟨x,hx,hP,?_⟩
  rintro ⟨t,ht⟩
  have he : spectralNorm ℚ_[p] L (a-x) = ‖c - t‖ := by
    rw [show a = algebraMap ℚ_[p] L c from rfl, ← ht, ← map_sub, spectralNorm_extends]
  have hlt : ‖c-t‖ < 1 := he.symm ▸ hP
  have hle : ‖c-t‖ ≤ (p : ℝ)⁻¹ := by
    simpa only [zpow_neg_one, neg_add_cancel, zpow_zero] using
      (Padic.norm_le_pow_iff_norm_lt_pow_add_one (c-t) (-1)).mpr (by simpa using hlt)
  exact (not_lt_of_ge hle) (show (p : ℝ)⁻¹ < ‖c-t‖ from he ▸ hgt)

end Yamamura.Research.PadicClusterNorm
