module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Shared poles in translated Cauchy rows

Linear combinations with many nonzero coefficients, and simultaneous removal
of the boundary denominators of a bilinear auxiliary polynomial.
-/

public section
namespace Yamamura.Research.OverlappingCauchyRows

open Polynomial Module

variable {F : Type*} [Field F]

/-- A linear system with r rows on w columns admits many simultaneous solutions
of large support. Evaluate polynomials of degree < r + l at distinct points. -/
theorem dense_kernel [DecidableEq F] {w r l : ℕ} (x : Fin w → F)
    (hx : Function.Injective x)
    (L : (Fin w → F) →ₗ[F] (Fin r → F)) :
    ∃ B : (Fin l → F) →ₗ[F] (Fin w → F),
      (∀ c, L (B c) = 0) ∧
      ∀ c, c ≠ 0 → w < (Finset.univ.filter fun i => B c i ≠ 0).card + (r+l) := by
  let E : (Fin (r+l) → F) →ₗ[F] (Fin w → F) :=
    (LinearMap.pi fun i => leval (x i)) ∘ₗ
      (degreeLT F (r+l)).subtype ∘ₗ (degreeLTEquiv F (r+l)).symm.toLinearMap
  let T := L ∘ₗ E
  have hdim : finrank F (Fin l → F) ≤ finrank F (LinearMap.ker T) := by
    have he := T.finrank_range_add_finrank_ker
    have hr := T.range.finrank_le
    simp only [finrank_pi, Fintype.card_fin] at he hr ⊢
    omega
  obtain ⟨U, hu⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let V := T.ker.subtype ∘ₗ U
  refine ⟨E ∘ₗ V, fun c => (U c).property, ?_⟩
  intro c hc
  let P := (degreeLTEquiv F (r+l)).symm (V c)
  have hp : P.val ≠ 0 := by
    intro h
    have h0 : P = 0 := Subtype.ext h
    have hv : V c = 0 := by
      simpa only [P, LinearEquiv.apply_symm_apply, map_zero] using
        congrArg (degreeLTEquiv F (r+l)) h0
    exact hc (hu (show U c = U 0 from (Subtype.ext hv : U c = 0).trans (map_zero U).symm))
  have hd : P.val.natDegree < r+l := by
    have h := mem_degreeLT.mp P.property
    rw [degree_eq_natDegree hp] at h
    exact WithBot.coe_lt_coe.mp h
  let Z := Finset.univ.filter fun i => (E ∘ₗ V) c i = 0
  have hz : Z.card ≤ P.val.natDegree := by
    rw [← Finset.card_image_of_injective Z hx]
    apply card_le_degree_of_subset_roots
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
    exact (mem_roots hp).mpr (Finset.mem_filter.mp hi).2
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => (E ∘ₗ V) c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  change Z.card + (Finset.univ.filter fun i => (E ∘ₗ V) c i ≠ 0).card = w at hs
  omega

variable {H A w d K : ℕ}

/-- Coefficients of a polynomial affine in each of two vectors of length H-1.
The two extra coordinates encode the constant and linear terms. -/
abbrev Box (F : Type*) [Field F] (H A : ℕ) :=
  (Fin H × Fin H) → ↥(degreeLT F A)

/-- Contract one index of the coefficient matrix against a pole direction. -/
noncomputable def contract (v : Fin H → F) (b : Bool) (j : Fin H) :
    Box F H A →ₗ[F] F[X] where
  toFun P := ∑ i, v i • (P (if b then (i,j) else (j,i))).val
  map_add' P Q := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' a P := by
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- The product of both boundary denominators divides a mixed coefficient.
There is no coprimality requirement, even for two coinciding poles. -/
theorem mixed_dvd (P : Box F H A) (v z : Fin H → F) (D E : F[X])
    (hl : ∀ j, D^2 ∣ contract v true j P)
    (hr : ∀ i, E^2 ∣ contract z false i P) :
    D * E ∣ ∑ j, z j • contract v true j P := by
  have hleft : D^2 ∣ ∑ j, z j • contract v true j P := by
    apply Finset.dvd_sum
    intro j _
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (hl j) _
  have hright : E^2 ∣ ∑ j, z j • contract v true j P := by
    have hswap : ∑ j, z j • contract v true j P = ∑ i, v i • contract z false i P := by
      simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, Bool.false_eq_true,
        ite_true, ite_false]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [hswap]
    apply Finset.dvd_sum
    intro i _
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (hr i) _
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
  rw [mul_pow, pow_two (∑ j, _)]
  exact mul_dvd_mul hleft hright

private noncomputable def remainder (D : F[X]) (hm : D.Monic) (hd : D.natDegree ≤ d) :
    F[X] →ₗ[F] ↥(degreeLT F (2*d)) :=
  (modByMonicHom (D^2)).codRestrict _ fun p => by
    rw [mem_degreeLT, modByMonicHom_apply]
    apply (degree_modByMonic_lt p (hm.pow 2)).trans_le
    apply degree_le_natDegree.trans
    rw [natDegree_pow]
    exact WithBot.coe_le_coe.mpr (Nat.mul_le_mul_left _ hd)

/-- Impose all boundary cancellations at once in addition to K tests with A
scalar conditions each. The tests can read the polynomial part at infinity. -/
theorem auxiliary (D : Fin w → F[X]) (hm : ∀ i, (D i).Monic)
    (hd : ∀ i, (D i).natDegree ≤ d) (v z : Fin w → Fin H → F)
    (test : Box F H A →ₗ[F] (Fin K × Fin A → F))
    (budget : K*A + w*2*H*(2*d) < H*H*A) :
    ∃ P : Box F H A, P ≠ 0 ∧ test P = 0 ∧
      (∀ i j, (D i)^2 ∣ contract (v i) true j P) ∧
      (∀ i j, (D i)^2 ∣ contract (z i) false j P) ∧
      ∀ i k, D i * D k ∣ ∑ j, z k j • contract (v i) true j P := by
  let B : Box F H A →ₗ[F] ((Fin w × Bool × Fin H) → ↥(degreeLT F (2*d))) :=
    LinearMap.pi fun ⟨i,b,j⟩ => (remainder (D i) (hm i) (hd i)) ∘ₗ
      contract (if b then v i else z i) b j
  let T := test.prod B
  have hn : ¬ Function.Injective T := by
    intro hi
    let : Module.Finite F ↥(degreeLT F A) :=
      Module.Finite.equiv (degreeLTEquiv F A).symm
    let : Module.Finite F ↥(degreeLT F (2*d)) :=
      Module.Finite.equiv (degreeLTEquiv F (2*d)).symm
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Box, finrank_prod, finrank_pi_fintype, (degreeLTEquiv F A).finrank_eq,
      (degreeLTEquiv F (2*d)).finrank_eq, finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, mul_one] at h
    exact budget.not_ge (by simpa only [mul_assoc] using h)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨P, hT, hne⟩ := hn
  have hB : B P = 0 := congrArg Prod.snd hT
  have hc (i : Fin w) (b : Bool) (j : Fin H) :
      (D i)^2 ∣ contract (if b then v i else z i) b j P :=
    (modByMonic_eq_zero_iff_dvd ((hm i).pow 2)).mp
      (congrArg Subtype.val (congrFun hB (i,b,j)))
  exact ⟨P, hne, congrArg Prod.fst hT, fun i => hc i true, fun i => hc i false,
    fun i k => mixed_dvd P (v i) (z k) (D i) (D k) (hc i true) (hc k false)⟩

private theorem small_prod {f g : F[X]} {a b : ℕ}
    (hf : f ∈ degreeLT F (a+1)) (hg : g ∈ degreeLT F (b+1)) :
    f*g ∈ degreeLT F (a+b+1) := by
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at hf hg ⊢
  exact natDegree_mul_le.trans (Nat.add_le_add hf hg)

/-- Polynomial elimination without determinants. To kill m pivot coordinates
of m+1 rows of degree at most a, weights of degree at most m*a suffice.
Every other coordinate of the same combination has degree at most (m+1)*a. -/
theorem eliminate {m a : ℕ} (R : Fin (m+1) → Fin m → F[X])
    (hr : ∀ i j, (R i j).natDegree ≤ a) :
    ∃ c : Fin (m+1) → F[X], c ≠ 0 ∧
      (∀ j, ∑ i, c i * R i j = 0) ∧
      ∀ g : Fin (m+1) → F[X], (∀ i, (g i).natDegree ≤ a) →
        (∑ i, c i * g i).natDegree ≤ (m+1)*a := by
  let U := degreeLT F (m*a+1)
  let V := degreeLT F (m*a+a+1)
  have hs (c : Fin (m+1) → U) (g : Fin (m+1) → F[X]) (hg : ∀ i, (g i).natDegree ≤ a) :
      ∑ i, (c i).val * g i ∈ V := by
    apply V.sum_mem
    intro i _
    apply small_prod (c i).property
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]
    exact hg i
  let T : (Fin (m+1) → U) →ₗ[F] (Fin m → V) := {
    toFun := fun c j => ⟨∑ i, (c i).val * R i j, hs c (fun i => R i j) (fun i => hr i j)⟩
    map_add' := by
      intro c e
      funext j
      apply Subtype.ext
      simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro b c
      funext j
      apply Subtype.ext
      simp [Finset.smul_sum] }
  have hn : ¬ Function.Injective T := by
    intro hi
    let : Module.Finite F U := Module.Finite.equiv (degreeLTEquiv F (m*a+1)).symm
    let : Module.Finite F V := Module.Finite.equiv (degreeLTEquiv F (m*a+a+1)).symm
    have hu : finrank F U = m*a+1 := by
      unfold U
      rw [(degreeLTEquiv F (m*a+1)).finrank_eq, finrank_pi, Fintype.card_fin]
    have hv : finrank F V = m*a+a+1 := by
      unfold V
      rw [(degreeLTEquiv F (m*a+a+1)).finrank_eq, finrank_pi, Fintype.card_fin]
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [finrank_pi_fintype, hu, hv, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    nlinarith
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hn
  push Not at hn
  obtain ⟨c, hc, hn⟩ := hn
  refine ⟨fun i => (c i).val, ?_, fun j => congrArg Subtype.val (congrFun hc j), ?_⟩
  · exact fun he => hn (funext fun i => Subtype.ext (congrFun he i))
  intro g hg
  have h := hs c g hg
  unfold V at h
  rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at h
  rw [Nat.succ_mul]
  exact h

/-- Numerical hypotheses for u = t = q, J = q-1 in the paper criterion.
Use H variables per side including the constant coordinate. -/
def SquareBudget (q r H w K A : ℕ) : Prop :=
  1 < H ∧ 0 < w ∧ w < q ∧ 0 < K ∧ K ≤ H*H ∧ H*H ≤ q ∧
  K*A + w*2*H*(2*(2*(H*H))) < H*H*A ∧
  H*H*A + (r + 2*(H-1))*q ≤ w*q ∧ w*q + H*H*A < q*q ∧
  A + 2*w*q < K*(q-w)

/-- A power-scale support test. At k=4 the degree condition already holds
for every q at the residual threshold, and the excluded range reaches 82. -/
theorem square_parameters {q k r : ℕ} (hk : 1 ≤ k) (hq : 19456*k^3 ≤ q)
    (hr : r + 16*k ≤ 9*k^2 + 2) :
    SquareBudget q r (8*k) (18*k^2) (37*k^2) (2736*k^3) := by
  have h2 : k ≤ k^2 := by nlinarith
  have h3 : k^2 ≤ k^3 := by nlinarith
  have h4 : k^3 ≤ k^4 := by nlinarith
  have h5 : 0 < k^5 := pow_pos hk _
  have hq' := Nat.mul_le_mul_left (k^2) hq
  have hd : r + 2*(8*k-1) ≤ 9*k^2 := by omega
  unfold SquareBudget
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith only [h5]
  · nlinarith only [hq', Nat.mul_le_mul_right q hd]
  · have hs : 28*k^2 < q := by omega
    have hp : 0 < q := by omega
    nlinarith only [hq', Nat.mul_lt_mul_of_pos_right hs hp]
  · rw [Nat.mul_sub]
    apply Nat.lt_sub_of_add_lt
    nlinarith only [hq', h4, show k^4 ≤ k^5 by nlinarith, h5]

/-- Specializing the integer parameters directly improves the first bound. -/
theorem threshold_parameters {q r : ℕ} (hq : 1284239 ≤ q) (hr : r ≤ 101) :
    SquareBudget q r 28 253 507 160401 := by
  have hh : r + 2*(28-1) ≤ 155 := by omega
  unfold SquareBudget
  refine ⟨by decide, by decide, by omega, by decide, by decide, by omega, by decide, ?_, ?_, ?_⟩
  · nlinarith only [Nat.mul_le_mul_right q hh, hq]
  · nlinarith only [hq, Nat.mul_le_mul_right q hq]
  · omega

/-- If one polynomial relation of degree at most r and all its shifts
through a are killed by L, then the image of L has dimension at most r.
No end coefficient of the relation is prescribed. -/
theorem shifted_rank {r a b : ℕ} (L : (Fin (r+a+1) → F) →ₗ[F] (Fin b → F))
    (C : F[X]) (hc : C ≠ 0) (hd : C.natDegree ≤ r)
    (h : ∀ D : F[X], D.natDegree ≤ a → ∀ hD : C*D ∈ degreeLT F (r+a+1),
      L (degreeLTEquiv F (r+a+1) ⟨C*D, hD⟩) = 0) :
    finrank F L.range ≤ r := by
  let U := degreeLT F (a+1)
  let V := degreeLT F (r+a+1)
  have hC : C ∈ degreeLT F (r+1) := by
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le]
    exact hd
  let T : U →ₗ[F] V := {
    toFun := fun f => ⟨C * f.val, small_prod hC f.property⟩
    map_add' := by
      intro f g
      apply Subtype.ext
      simp [mul_add]
    map_smul' := by
      intro t f
      apply Subtype.ext
      exact mul_smul_comm t C f.val }
  let G := (degreeLTEquiv F (r+a+1)).toLinearMap ∘ₗ T
  have bound (D : F[X]) (hD : D ∈ degreeLT F (a+1)) : D.natDegree ≤ a := by
    rwa [degreeLT_succ_eq_degreeLE, mem_degreeLE, ← natDegree_le_iff_degree_le] at hD
  have hg (f : U) : G f ∈ L.ker :=
    h f.val (bound f.val f.property) (small_prod hC f.property)
  let I := G.codRestrict L.ker hg
  have hinj : Function.Injective I := by
    intro f g heq
    have he : T f = T g :=
      (degreeLTEquiv F (r+a+1)).injective (congrArg Subtype.val heq)
    apply Subtype.ext
    exact mul_left_cancel₀ hc (show C * f.val = C * g.val from congrArg Subtype.val he)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  have he := L.finrank_range_add_finrank_ker
  unfold U at hle
  rw [(degreeLTEquiv F (a+1)).finrank_eq, finrank_pi, Fintype.card_fin] at hle
  rw [finrank_pi, Fintype.card_fin] at he
  omega

/-- Turn such a relation into the dense rows used in the translated
auxiliary system. In the application L reads a rectangle of a Hankel matrix. -/
theorem shifted_dense [DecidableEq F] {r a b l : ℕ}
    (L : (Fin (r+a+1) → F) →ₗ[F] (Fin b → F))
    (x : Fin (r+a+1) → F) (hx : Function.Injective x)
    (C : F[X]) (hc : C ≠ 0) (hd : C.natDegree ≤ r)
    (h : ∀ D : F[X], D.natDegree ≤ a → ∀ hD : C*D ∈ degreeLT F (r+a+1),
      L (degreeLTEquiv F (r+a+1) ⟨C*D, hD⟩) = 0) :
    ∃ B : (Fin l → F) →ₗ[F] (Fin (r+a+1) → F),
      (∀ c, L (B c) = 0) ∧
      ∀ c, c ≠ 0 → r+a+1 < (Finset.univ.filter fun i => B c i ≠ 0).card + (r+l) := by
  have hr : finrank F L.range ≤ finrank F (Fin r → F) := by
    rw [finrank_pi, Fintype.card_fin]
    exact shifted_rank L C hc hd h
  obtain ⟨J,hJ⟩ := finrank_le_iff_exists_linearMap.mp hr
  obtain ⟨B,hB,hwt⟩ := dense_kernel (l := l) x hx (J ∘ₗ L.rangeRestrict)
  refine ⟨B, ?_, hwt⟩
  intro c
  have hz : L.rangeRestrict (B c) = 0 := hJ ((hB c).trans (map_zero J).symm)
  exact congrArg Subtype.val hz

/-- Both Cauchy matrices used for small characteristics, and the
specialization of the high block at zero, have trivial kernel. -/
theorem cauchy_kernel {n : ℕ} (x z c : Fin (n+1) → F)
    (hx : Function.Injective x) (hz : Function.Injective z)
    (hreg : ∀ i j, x i ≠ z j)
    (hv : ∀ i, ∑ j, c j / (x i - z j) = 0) : c = 0 := by
  classical
  let P : F[X] := ∑ j, C (c j) *
    ∏ k ∈ Finset.univ.erase j, (X - C (z k))
  have hd : P.natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_prod_le _ _).trans
    simp [Finset.card_erase_of_mem]
  have he (i : Fin (n+1)) : P.eval (x i) = 0 := by
    let D := ∏ j, (x i - z j)
    calc
      _ = (∑ j, c j / (x i - z j)) * D := by
        simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X,
          Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        unfold D
        rw [← Finset.prod_erase_mul _ _ hj, mul_comm (∏ k ∈ Finset.univ.erase j, (x i - z k)),
          ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr (hreg i j))]
      _ = 0 := by rw [hv, zero_mul]
  have hp : P = 0 := by
    by_contra hn
    have h : (Finset.univ.image x).card ≤ P.natDegree := by
      apply card_le_degree_of_subset_roots
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
      exact (mem_roots hn).mpr (he i)
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin] at h
    omega
  funext j
  have h : P.eval (z j) = 0 := by rw [hp, eval_zero]
  simp only [P, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X] at h
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)] at h
  · exact (mul_eq_zero.mp h).resolve_right (Finset.prod_ne_zero_iff.mpr fun k hk =>
      sub_ne_zero.mpr (hz.ne (Finset.mem_erase.mp hk).1.symm))
  · intro i _ hi
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ j⟩)
      (sub_self (z j)), mul_zero]

end Yamamura.Research.OverlappingCauchyRows
