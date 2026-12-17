module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Filling the span of ordinary shifts of unequal polynomial rows -/

public section
namespace Yamamura.Research.ClippedRowRank

open Module

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The increments of the dimension of a sequence of shift spans decrease.
For polynomials one takes multiplication by X on the full polynomial ring. -/
theorem shift_concavity (T : V →ₗ[𝕜] V) (hT : Function.Injective T)
    (S : ℕ → Submodule 𝕜 V) (hfin : ∀ j, FiniteDimensional 𝕜 (S j))
    (hstep : ∀ j, S (j+1) = S j ⊔ (S j).map T) (j : ℕ) :
    finrank 𝕜 (S (j+2)) + finrank 𝕜 (S j) ≤ 2 * finrank 𝕜 (S (j+1)) := by
  have hsub : S j ≤ S (j+1) := by rw [hstep j]; exact le_sup_left
  have him : (S j).map T ≤ S (j+1) := by rw [hstep j]; exact le_sup_right
  have hle : (S j).map T ≤ S (j+1) ⊓ (S (j+1)).map T :=
    le_inf him (Submodule.map_mono hsub)
  let _ := hfin j
  let _ := hfin (j+1)
  have hlow := Submodule.finrank_mono hle
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (S (j+1)) ((S (j+1)).map T)
  rw [← (Submodule.equivMapOfInjective T hT (S j)).finrank_eq] at hlow
  rw [← hstep (j+1), ← (Submodule.equivMapOfInjective T hT (S (j+1))).finrank_eq] at hdim
  rw [show j + 1 + 1 = j + 2 by rfl] at hdim
  omega

/-- If the eventual dimension is u+j, a deficiency of at most c at k
is completely gone at k+c. No subtraction of dimensions is needed. -/
theorem fill (r : ℕ → ℕ) (hd : ∀ j, r (j+2) + r j ≤ 2 * r (j+1))
    {k c u : ℕ} (hstart : u + k ≤ r k + c) (hcap : r (k+c) ≤ u + (k+c))
    (hlater : ∃ N, k+c ≤ N ∧ u + N ≤ r N) :
    r (k+c) = u + (k+c) := by
  by_contra h
  obtain ⟨N, hN, hfull⟩ := hlater
  have grow (i : ℕ) (hi : i < k+c) : r i + 2 ≤ r (i+1) := by
    by_contra! hs
    have slow (j : ℕ) (hj : i ≤ j) : r (j+1) ≤ r j + 1 := by
      induction j, hj using Nat.le_induction with
      | base => omega
      | succ j _ ih =>
        change r (j+2) ≤ r (j+1) + 1
        have := hd j
        omega
    have loss (j : ℕ) (hj : k+c ≤ j) : r j < u + j := by
      induction j, hj using Nat.le_induction with
      | base => omega
      | succ j hle ih => have := slow j (by omega); omega
    exact (loss N hN).not_ge hfull
  have lower (i : ℕ) (hi : i ≤ c) : r k + 2*i ≤ r (k+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc]
      have := grow (k+i) (by omega)
      specialize ih (by omega)
      omega
  have := lower c le_rfl
  omega

/-- With u coefficient positions the central Cauchy columns at shift k
give u-1-k independent columns. Only 3k+1 shifts are needed for full rank. -/
theorem clipped_rank (T : V →ₗ[𝕜] V) (hT : Function.Injective T)
    (S : ℕ → Submodule 𝕜 V) (hfin : ∀ j, FiniteDimensional 𝕜 (S j))
    (hstep : ∀ j, S (j+1) = S j ⊔ (S j).map T)
    {u k : ℕ} (hcenter : u ≤ finrank 𝕜 (S k) + k + 1)
    (hcap : finrank 𝕜 (S (3*k+1)) ≤ u + (3*k+1))
    (hlater : ∃ N, 3*k+1 ≤ N ∧ u + N ≤ finrank 𝕜 (S N)) :
    finrank 𝕜 (S (3*k+1)) = u + (3*k+1) := by
  rw [show 3*k+1 = k+(2*k+1) by omega] at hcap hlater ⊢
  exact fill (fun j => finrank 𝕜 (S j)) (shift_concavity T hT S hfin hstep)
    (by omega) hcap hlater

open Polynomial

private theorem mul_mem (S : ℕ → Submodule 𝕜 𝕜[X])
    (hstep : ∀ j, S (j+1) = S j ⊔ (S j).map (LinearMap.mul 𝕜 𝕜[X] X))
    {f a : 𝕜[X]} (hf : f ∈ S 0) {N : ℕ} (ha : a.natDegree ≤ N) :
    a * f ∈ S N := by
  classical
  have hmono : Monotone S := monotone_nat_of_le_succ fun j => by
    rw [hstep j]
    exact le_sup_left
  have hpow (i : ℕ) : X^i * f ∈ S i := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [hstep i, pow_succ', mul_assoc]
      exact (show (S i).map (LinearMap.mul 𝕜 𝕜[X] X) ≤ _ from le_sup_right)
        ⟨_, ih, rfl⟩
  have hle : degreeLT 𝕜 (N+1) ≤ (S N).comap (LinearMap.mul 𝕜 𝕜[X] f) := by
    rw [degreeLT_eq_span_X_pow, Submodule.span_le]
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    change f * X^i ∈ S N
    rw [mul_comm]
    exact hmono (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) (hpow i)
  rw [mul_comm]
  apply hle (show a ∈ degreeLT 𝕜 (N+1) from ?_)
  exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)))

private theorem dimension (𝕜 : Type*) [Field 𝕜] (n : ℕ) :
    finrank 𝕜 (degreeLT 𝕜 n) = n := by
  rw [finrank_eq_card_basis (degreeLT.basis 𝕜 n), Fintype.card_fin]

/-- Two coprime rows suffice for eventual fullness, provided one has
maximal degree. The other row may be shorter. -/
theorem eventual (S : ℕ → Submodule 𝕜 𝕜[X])
    (hstep : ∀ j, S (j+1) = S j ⊔ (S j).map (LinearMap.mul 𝕜 𝕜[X] X))
    {f g : 𝕜[X]} (hf : f ∈ S 0) (hg : g ∈ S 0) (hne : f ≠ 0)
    (hcop : IsCoprime f g) (h : ℕ) :
    ∃ N, h ≤ N ∧ degreeLT 𝕜 (f.natDegree + 1 + N) ≤ S N := by
  obtain ⟨a, b, hab⟩ := hcop
  let N := h + f.natDegree + a.natDegree + b.natDegree
  refine ⟨N, by unfold N; omega, ?_⟩
  intro P hP
  have hrem : (P % f).natDegree ≤ f.natDegree :=
    natDegree_le_of_degree_le ((degree_mod_lt P hne).le.trans degree_le_natDegree)
  have hquot : (P / f).natDegree ≤ N := by
    by_cases hz : P / f = 0
    · simp [hz]
    have hdeg := degree_add_div hne (le_of_not_gt (mt (Polynomial.div_eq_zero_iff hne).mpr hz))
    have hu := mem_degreeLT.mp hP
    rw [← hdeg, degree_eq_natDegree hne, degree_eq_natDegree hz, ← Nat.cast_add] at hu
    have := Nat.cast_lt (α := WithBot ℕ) |>.mp hu
    omega
  have h₁ := mul_mem S hstep (a := (P % f) * a) hf
    (N := N) (natDegree_mul_le.trans (by unfold N; omega))
  have h₂ := mul_mem S hstep (a := (P % f) * b) hg
    (N := N) (natDegree_mul_le.trans (by unfold N; omega))
  have hr := (S N).add_mem h₁ h₂
  rw [mul_assoc, mul_assoc (P % f) b, ← mul_add, hab, mul_one] at hr
  simpa only [EuclideanDomain.mod_add_div'] using
    (S N).add_mem hr (mul_mem S hstep hf hquot)

/-- A dimension certificate for the unwrapped coefficient columns and
coprimality suffice for the shortened ordinary shift matrix to be full. -/
theorem polynomial_fill (S : ℕ → Submodule 𝕜 𝕜[X])
    (hstep : ∀ j, S (j+1) = S j ⊔ (S j).map (LinearMap.mul 𝕜 𝕜[X] X))
    {f g : 𝕜[X]} (hf : f ∈ S 0) (hg : g ∈ S 0) (hne : f ≠ 0)
    (hcop : IsCoprime f g) (hdeg : S 0 ≤ degreeLT 𝕜 (f.natDegree + 1))
    {k : ℕ} (hcenter : f.natDegree ≤ finrank 𝕜 (S k) + k) :
    S (3*k+1) = degreeLT 𝕜 (f.natDegree + 1 + (3*k+1)) := by
  have bound (j : ℕ) : S j ≤ degreeLT 𝕜 (f.natDegree + 1 + j) := by
    induction j with
    | zero => exact hdeg
    | succ j ih =>
      rw [hstep]
      refine sup_le (ih.trans (degreeLT_mono (by omega))) ?_
      rintro _ ⟨p, hp, rfl⟩
      change X * p ∈ _
      rw [mem_degreeLT, degree_mul, degree_X, add_comm (1 : WithBot ℕ),
        ← Nat.add_assoc, Nat.cast_add _ 1, Nat.cast_one]
      have hp' := mem_degreeLT.mp (ih hp)
      by_cases hz : p = 0
      · simp [hz]
      rw [degree_eq_natDegree hz] at hp' ⊢
      rw [← Nat.cast_one (R := WithBot ℕ), ← Nat.cast_add, ← Nat.cast_add, Nat.cast_lt]
      exact Nat.add_lt_add_right (Nat.cast_lt.mp hp') 1
  have hfin (j : ℕ) : FiniteDimensional 𝕜 (S j) :=
    Submodule.finiteDimensional_of_le (bound j)
  have cap := Submodule.finrank_mono (bound (3*k+1))
  rw [dimension] at cap
  obtain ⟨N, hN, hle⟩ := eventual S hstep hf hg hne hcop (3*k+1)
  have hs : S N = degreeLT 𝕜 (f.natDegree + 1 + N) := le_antisymm (bound N) hle
  apply Submodule.eq_of_le_of_finrank_le (bound _)
  rw [dimension]
  exact (clipped_rank (LinearMap.mul 𝕜 𝕜[X] X) (mul_right_injective₀ X_ne_zero)
    S hfin hstep (by omega) cap ⟨N, hN, by rw [hs, dimension]⟩).ge

end Yamamura.Research.ClippedRowRank
