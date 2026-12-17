module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! # Translation of long Cauchy rows

The backward shift of a geometric Cauchy row has only two boundary terms.
The key obstruction in the auxiliary-polynomial argument is that subtracting
a short rational function cannot turn a combination of disjoint rows into
an eigenfunction of a nonzero translation. All identities below are
polynomial identities after clearing denominators. In particular, a common
factor of the two polynomials is permitted in the orbit argument.
-/

public section

namespace Yamamura.Research.LongCauchyRows

open Polynomial Finset

variable {F : Type*} [Field F]

/-- The identity also applies with indeterminate x in a rational function field. -/
theorem backward (u : ℕ) (x t y : F) :
    (∑ j ∈ range u, y ^ j / (x - t + j * t)) =
    y * (∑ j ∈ range u, y ^ j / (x + j * t)) + 1 / (x - t) -
      y ^ u / (x - t + u * t) := by
  have h := sum_range_succ' (fun j : ℕ ↦ y ^ j / (x - t + j * t)) u
  rw [sum_range_succ] at h
  simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero] at h
  rw [eq_sub_iff_add_eq, h, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_succ, pow_succ', mul_div_assoc]
  congr 2
  ring

private theorem iterate_shift {A B : F[X]} {b y : F} (hB : B ≠ 0)
    (h : A.comp (X + C b) * B = C y * A * B.comp (X + C b)) (k : ℕ) :
    A.comp (X + C (k * b)) * B =
      C (y ^ k) * A * B.comp (X + C (k * b)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let S : F[X] := X + C (k * b)
    have hn : B.comp S ≠ 0 := mt comp_X_add_C_eq_zero_iff.mp hB
    have he := congrArg (fun P : F[X] ↦ P.comp S) h
    have hs : (X + C b).comp S = X + C (((k+1 : ℕ) : F) * b) := by
      rw [add_comp, X_comp, C_comp, Nat.cast_succ, add_mul, one_mul, map_add, ← add_assoc]
    simp only [mul_comp, C_comp, comp_assoc, hs] at he
    apply mul_right_cancel₀ hn
    change A.comp S * B = C (y ^ k) * A * B.comp S at ih
    rw [mul_right_comm, he, mul_right_comm _ (B.comp _), mul_assoc (C y), ih,
      pow_succ, map_mul C (y ^ k) y]
    ring

/-- A genuine finite pole forces at least p possible poles for an eigenfunction
of translation. No coprimality or nontriviality of the eigenvalue is required
beyond the hypothesis that y is nonzero. -/
theorem pole_orbit {p : ℕ} [CharP F p] {A B : F[X]} {b y a : F}
    (hb : b ≠ 0) (hy : y ≠ 0) (hB : B ≠ 0)
    (ha : A.eval a ≠ 0) (hz : B.eval a = 0)
    (h : A.comp (X + C b) * B = C y * A * B.comp (X + C b)) :
    p ≤ B.natDegree := by
  by_contra! hlt
  apply hB
  let f : Fin p → F := fun i ↦ a + (i.val : F) * b
  refine B.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f := f) ?_ ?_ ?_
  · intro i j he
    apply Fin.ext
    apply CharP.natCast_injOn_Iio F p (x₁ := i.val) (x₂ := j.val) i.isLt j.isLt
    exact mul_right_cancel₀ hb (add_left_cancel he)
  · intro i
    have he := congrArg (eval a) (iterate_shift hB h i.val)
    simp only [eval_mul, eval_comp, eval_add, eval_X, eval_C, hz, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (pow_ne_zero _ hy) ha)
  · simpa using hlt

/-- A rational function N/D with u certified finite poles cannot become
a translation eigenfunction after adding P/Q with deg Q < u, provided
the joint denominator has degree less than the characteristic. -/
theorem no_short_correction {p u : ℕ} [CharP F p] {D N P Q : F[X]} {b y : F}
    (hb : b ≠ 0) (hy : y ≠ 0) (hD : D ≠ 0) (hQ : Q ≠ 0)
    (hq : Q.natDegree < u) (hp : D.natDegree + Q.natDegree < p)
    (z : Fin u → F) (hz : Function.Injective z)
    (hd : ∀ i, D.eval (z i) = 0) (hn : ∀ i, N.eval (z i) ≠ 0) :
    (N * Q + P * D).comp (X + C b) * (D * Q) ≠
      C y * (N * Q + P * D) * (D * Q).comp (X + C b) := by
  intro he
  have hex : ∃ i, Q.eval (z i) ≠ 0 := by
    by_contra! h
    exact hQ (Q.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hz h (by simpa using hq))
  obtain ⟨i, hi⟩ := hex
  have ha : (N * Q + P * D).eval (z i) ≠ 0 := by
    rw [eval_add, eval_mul, eval_mul, hd, mul_zero, add_zero]
    exact mul_ne_zero (hn i) hi
  have h := pole_orbit (p := p) hb hy (mul_ne_zero hD hQ) ha
    (by rw [eval_mul, hd, zero_mul]) he
  exact hp.not_ge (h.trans (natDegree_mul_le))

/-- L consecutive points and K backward translates. The offset is the last point
of the original interval. The same grid with offset zero indexes the poles. -/
def grid {L K : ℕ} (a : F) (t : ℕ) (i : Fin L × Fin K) : F :=
  a - ((i.1.val + t * i.2.val : ℕ) : F)

theorem grid_injective {p L K t : ℕ} [CharP F p] (a : F)
    (hL : L ≤ t) (hp : L + t * (K - 1) ≤ p) :
    Function.Injective (grid (L := L) (K := K) a t) := by
  have bound (i : Fin L × Fin K) : i.1.val + t * i.2.val < p := by
    have hm := Nat.mul_le_mul_left t (show i.2.val ≤ K - 1 by omega)
    omega
  intro i j he
  have h := CharP.natCast_injOn_Iio F p (x₁ := i.1.val + t * i.2.val)
    (x₂ := j.1.val + t * j.2.val) (bound i) (bound j) (sub_right_injective he)
  have hr := congrArg (· % t) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_of_lt_of_le i.1.isLt hL),
    Nat.mod_eq_of_lt (lt_of_lt_of_le j.1.isLt hL)] at hr
  rw [hr] at h
  exact Prod.ext (Fin.ext hr) (Fin.ext (Nat.mul_left_cancel (by omega) (add_left_cancel h)))

/-- Distinct grid zeros bound the degree of the auxiliary numerator. -/
theorem grid_bound {p L K t : ℕ} [CharP F p] {A : F[X]} (a : F)
    (hL : L ≤ t) (hp : L + t * (K - 1) ≤ p) (ha : A ≠ 0)
    (hz : ∀ i : Fin L × Fin K, A.eval (grid a t i) = 0) :
    L * K ≤ A.natDegree := by
  by_contra! hlt
  exact ha (A.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (grid_injective a hL hp) hz (by simpa only [Fintype.card_prod, Fintype.card_fin] using hlt))

/-- Common denominator of w rows, each with u poles. -/
noncomputable def denom (F : Type*) [Field F] (w u t : ℕ) : F[X] :=
  ∏ i : Fin w × Fin u, (X - C (grid (0 : F) t i))

/-- Numerator with residues cᵢ yʲ at the poles −i−tj. Some cᵢ may vanish. -/
noncomputable def numer {w : ℕ} (u t : ℕ) (c : Fin w → F) (y : F) : F[X] :=
  ∑ i : Fin w × Fin u, C (c i.1 * y ^ i.2.val) *
    ∏ j ∈ univ.erase i, (X - C (grid (0 : F) t j))

/-- For a nonzero combination of shifted geometric rows, a correction P/Q making
the sum an eigenfunction of translation must have denominator degree at least u. -/
theorem row_obstruction {p w u t : ℕ} [CharP F p] (hw : w ≤ t)
    (hp : w + t * (u - 1) ≤ p) (hsize : w * u + u ≤ p)
    {b y : F} (hb : b ≠ 0) (hy : y ≠ 0) {c : Fin w → F}
    (i : Fin w) (hi : c i ≠ 0) {P Q : F[X]} (hQ : Q ≠ 0)
    (h : (numer u t c y * Q + P * denom F w u t).comp (X + C b) * (denom F w u t * Q) =
      C y * (numer u t c y * Q + P * denom F w u t) * (denom F w u t * Q).comp (X + C b)) :
    u ≤ Q.natDegree := by
  by_contra! hq
  have hD : denom F w u t ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
  have hdeg : (denom F w u t).natDegree = w * u := by
    unfold denom
    rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp
  have hinj := grid_injective (0 : F) hw hp
  let z : Fin u → F := fun j ↦ grid (0 : F) t (i,j)
  refine no_short_correction (p := p) hb hy hD hQ hq (by omega) z
    (fun _ _ he ↦ congrArg Prod.snd (hinj he)) ?_ ?_ h
  · intro j
    rw [denom, eval_prod]
    exact prod_eq_zero (mem_univ (i,j)) (by rw [eval_sub, eval_X, eval_C, sub_self])
  · intro j
    rw [numer, eval_finsetSum, sum_eq_single_of_mem (i,j) (mem_univ _)]
    · rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero (mul_ne_zero hi (pow_ne_zero _ hy)) (prod_ne_zero_iff.mpr ?_)
      intro k hk
      rw [eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (fun he ↦ (mem_erase.mp hk).1 (hinj he).symm)
    · intro k _ hk
      rw [eval_mul, eval_prod]
      rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hk, mem_univ _⟩)
        (by rw [eval_sub, eval_X, eval_C, sub_self]), mul_zero]

variable {ι : Type*} [Fintype ι]

/-- Linear combination of polynomial columns with scalar coefficients. -/
noncomputable def mix (g : ι → F[X]) : (ι → F) →ₗ[F] F[X] where
  toFun c := ∑ i, c i • g i
  map_add' c d := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_assoc]

private theorem degree_mix {A : ℕ} {g : ι → F[X]} (hg : ∀ i, (g i).natDegree ≤ A)
    (c : ι → F) : (mix g c).natDegree ≤ A :=
  natDegree_sum_le_of_forall_le univ (fun i ↦ c i • g i)
    fun i _ ↦ (natDegree_smul_le _ _).trans (hg i)

/-- Each backward shift costs at most two linear factors per row. Count all
coefficient equations, including k = 0, and kill the K polynomials at once. -/
theorem auxiliary {K A w : ℕ} (s : Fin K → ι → F[X])
    (hs : ∀ k i, (s k i).natDegree ≤ A + 2 * w * k.val)
    (hdim : K * (A + 1) + w * K * (K - 1) < Fintype.card ι) :
    ∃ c : ι → F, c ≠ 0 ∧ ∀ k, mix (s k) c = 0 := by
  let T : (ι → F) →ₗ[F] ((k : Fin K) → Fin (A + 2 * w * k.val + 1) → F) :=
    LinearMap.pi fun k ↦ LinearMap.pi fun j ↦ (lcoeff F j.val).comp (mix (s k))
  have hcount : (∑ k : Fin K, (A + 2 * w * k.val + 1)) =
      K * (A + 1) + w * K * (K - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ A + 2 * w * k + 1) K,
      sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, sum_const, sum_const,
      card_range, smul_eq_mul, smul_eq_mul, mul_assoc w K,
      ← sum_range_id_mul_two]
    ring
  have hker : T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi_fintype, Module.finrank_pi]
    simpa only [Module.finrank_pi, Fintype.card_fin, hcount] using
      (show K * (A + 1) + w * K * (K - 1) < Fintype.card ι from hdim)
  obtain ⟨c,hc,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨c,hne,fun k ↦ ?_⟩
  ext j
  rw [coeff_zero]
  by_cases hj : j < A + 2 * w * k.val + 1
  · exact congrFun (congrFun (LinearMap.mem_ker.mp hc) k) (⟨j,hj⟩ : Fin _)
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (degree_mix (hs k) c) (by omega))

/-- If the global columns are independent and the local columns specialize to
them up to a common factor on every translated grid slice, there cannot be
more grid points than the global numerator degree bound. -/
theorem shifted_bound {p K A w L t D : ℕ} [CharP F p] (a : F)
    (hL : L ≤ t) (hp : L + t * (K - 1) ≤ p)
    (g : ι → F[X]) (hg : ∀ i, (g i).natDegree ≤ D)
    (hind : ∀ c, c ≠ 0 → mix g c ≠ 0)
    (s : Fin K → ι → F[X]) (hs : ∀ k i, (s k i).natDegree ≤ A + 2 * w * k.val)
    (hdim : K * (A + 1) + w * K * (K - 1) < Fintype.card ι)
    (hmatch : ∀ j : Fin L × Fin K, ∃ r : F, ∀ i,
      (g i).eval (grid a t j) = r * (s j.2 i).eval (a - j.1.val)) :
    L * K ≤ D := by
  obtain ⟨c,hne,hc⟩ := auxiliary s hs hdim
  refine le_trans (grid_bound a hL hp (hind c hne) ?_) (degree_mix hg c)
  intro j
  obtain ⟨r,hr⟩ := hmatch j
  have hm : eval (a - j.1.val) (mix (s j.2) c) = 0 := by rw [hc, eval_zero]
  rw [show mix g c = ∑ i, c i • g i from rfl, eval_finsetSum]
  change eval _ (∑ i, c i • s j.2 i) = 0 at hm
  rw [eval_finsetSum] at hm
  rw [← mul_zero r, ← hm, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_eq_C_mul, smul_eq_C_mul, eval_mul, eval_mul, eval_C, eval_C, hr, mul_left_comm]

end Yamamura.Research.LongCauchyRows
