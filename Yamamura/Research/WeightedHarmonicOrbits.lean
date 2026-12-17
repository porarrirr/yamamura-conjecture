module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Weighted degrees in the differential operator for simultaneous harmonic zeros

The two coordinates are the degree in X and the weight with Z of weight 1
and Yᵢ of weight aᵢ. The latter does not grow with the order of the jet.
See research/strategies/weighted-harmonic-orbits.md for the orbit argument.
-/

@[expose] public section
noncomputable section

namespace Yamamura.Research.WeightedHarmonicOrbits

open MvPolynomial Finset
open scoped Pointwise

variable {σ ι K : Type*} [CommRing K]

/-- All monomials have weight at most b, including when the polynomial vanishes. -/
def Bound (w : σ → ℕ) (b : ℕ) (P : MvPolynomial σ K) : Prop :=
  ∀ m ∈ P.support, Finsupp.weight w m ≤ b

namespace Bound

variable {P Q : MvPolynomial σ K} {b c : ℕ} {w : σ → ℕ}

private theorem mono (hp : Bound w b P) (h : b ≤ c) : Bound w c P :=
  fun m hm => (hp m hm).trans h

private theorem add (hp : Bound w b P) (hq : Bound w b Q) : Bound w b (P + Q) := by
  classical
  intro m hm
  rcases mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp _ h
  · exact hq _ h

private theorem sub (hp : Bound w b P) (hq : Bound w b Q) : Bound w b (P - Q) := by
  intro m hm
  by_cases h : m ∈ P.support
  · exact hp _ h
  apply hq
  rw [mem_support_iff] at hm ⊢
  rw [coeff_sub, notMem_support_iff.mp h, zero_sub, neg_ne_zero] at hm
  exact hm

private theorem mul (hp : Bound w b P) (hq : Bound w c Q) : Bound w (b+c) (P*Q) := by
  classical
  intro m hm
  obtain ⟨l, hl, r, hr, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hm)
  rw [map_add]
  exact Nat.add_le_add (hp _ hl) (hq _ hr)

private theorem sum {s : Finset ι} {f : ι → MvPolynomial σ K} (h : ∀ i ∈ s, Bound w b (f i)) :
    Bound w b (∑ i ∈ s, f i) := by
  classical
  intro m hm
  obtain ⟨i, hi, hmi⟩ := mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact h i hi _ hmi

private theorem const (w : σ → ℕ) (c : K) : Bound w 0 (C c) := by
  intro m hm
  have h : m ∈ ({0} : Finset (σ →₀ ℕ)) := support_monomial_subset hm
  rw [mem_singleton.mp h, map_zero]

private theorem var (w : σ → ℕ) (i : σ) : Bound w (w i) (X i : MvPolynomial σ K) := by
  intro m hm
  have he : m = Finsupp.single i 1 := mem_singleton.mp (support_monomial_subset hm)
  simp [he, Finsupp.weight_single]

private theorem powVar (w : σ → ℕ) (i : σ) (n : ℕ) :
    Bound w (n * w i) (X i ^ n : MvPolynomial σ K) := by
  intro m hm
  rw [X_pow_eq_monomial] at hm
  have he : m = Finsupp.single i n := mem_singleton.mp (support_monomial_subset hm)
  simp [he, Finsupp.weight_single]

private theorem oneSub (w : σ → ℕ) (i : σ) (n : ℕ) :
    Bound w (n * w i) (1 - X i ^ n : MvPolynomial σ K) := by
  apply sub _ (powVar w i n)
  simpa using (const w (1 : K)).mono (Nat.zero_le (n * w i))

private theorem factors (w : σ → ℕ) (x : σ) (a : ι → ℕ) (s : Finset ι) :
    Bound w ((∑ i ∈ s, a i) * w x)
      (∏ i ∈ s, (1 - X x ^ a i : MvPolynomial σ K)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const w (1 : K)
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, add_mul]
    exact (oneSub w x (a i)).mul ih

/-- Multiplying a partial derivative by a polynomial of weight at most
w i + c costs only c. The coefficient formula also works in characteristic p. -/
theorem field_term {i : σ} (hp : Bound w b P) (hq : Bound w (w i + c) Q) :
    Bound w (b+c) (Q * pderiv i P) := by
  classical
  intro m hm
  obtain ⟨l, hl, r, hr, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  have h : r + Finsupp.single i 1 ∈ P.support := by
    rw [mem_support_iff, Ne]
    intro he
    rw [mem_support_iff, coeff_pderiv, he, zero_mul] at hr
    exact hr rfl
  have h₁ := hp _ h
  have h₂ := hq _ hl
  rw [map_add, Finsupp.weight_single, one_smul] at h₁
  rw [map_add]
  omega

end Bound

variable [Fintype ι] [DecidableEq ι]

/-- Cleared Euler operator for Z=X^j and Yᵢ=Hⱼ(X^(aᵢ)). -/
def step (x z : σ) (y : ι → σ) (a : ι → ℕ) (j : ℕ)
    : Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  let L := ∏ i, (1 - X x ^ a i : MvPolynomial σ K)
  (X x * L) • pderiv (R := K) x + (X z * (C (j : K) * L)) • pderiv (R := K) z +
    ∑ i, (C (a i : K) * X x ^ a i *
        (∏ r ∈ univ.erase i, (1 - X x ^ a r)) * (1 - X z ^ a i)) • pderiv (R := K) (y i)

variable {x z : σ} {y : ι → σ} {a : ι → ℕ} {j b : ℕ} {P : MvPolynomial σ K}

/-- A single inequality simultaneously controls the horizontal and vertical degrees. -/
theorem step_bound {w : σ → ℕ} (hy : ∀ i, a i * w z ≤ w (y i))
    (hp : Bound w b P) : Bound w (b + (∑ i, a i) * w x) (step x z y a j P) := by
  simp only [step, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hL := Bound.factors (K := K) w x a univ
  refine Bound.add (Bound.add (hp.field_term ((Bound.var w x).mul hL)) ?_) ?_
  · apply hp.field_term
    apply (Bound.var w z).mul
    simpa using (Bound.const w (j : K)).mul hL
  · apply Bound.sum
    intro i _
    apply hp.field_term
    have ht := (((Bound.const w (a i : K)).mul (Bound.powVar w x (a i))).mul
      (Bound.factors w x a (univ.erase i))).mul (Bound.oneSub w z (a i))
    refine ht.mono ?_
    rw [zero_add, ← add_mul, Finset.add_sum_erase _ _ (mem_univ i), add_comm]
    exact Nat.add_le_add_right (hy i) _

/-- Iterate without charging a fresh Z-degree for each derivative. -/
theorem iterate_bound {w : σ → ℕ} (hy : ∀ i, a i * w z ≤ w (y i))
    (hp : Bound w b P) (t : ℕ) :
    Bound w (b + t * ((∑ i, a i) * w x)) ((⇑(step x z y a j))^[t] P) := by
  induction t with
  | zero => simpa using hp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]
    exact step_bound hy ih

/-- The surviving X^u Z^v coefficients after setting all the Yᵢ to zero lie in
an explicit rectangle, independently of the number of Yᵢ variables. -/
theorem jet_rectangle [DecidableEq σ] {w : σ → ℕ} {A B : ℕ}
    (hx : w x = 0) (hz : w z = 1) (hy : ∀ i, a i ≤ w (y i))
    (h₁ : Bound (Pi.single x 1) A P) (h₂ : Bound w B P) (t u v : ℕ)
    (h : ((⇑(step x z y a j))^[t] P).coeff
      (Finsupp.single x u + Finsupp.single z v) ≠ 0) :
    u ≤ A + t * ∑ i, a i ∧ v ≤ B := by
  have hne : z ≠ x := by rintro rfl; omega
  have hu := iterate_bound (x := x) (z := z) (y := y) (a := a) (j := j)
    (by intro i; simp [hne]) h₁ t _ (mem_support_iff.mpr h)
  have hv := iterate_bound (x := x) (z := z) (y := y) (a := a) (j := j)
    (by simpa [hz] using hy) h₂ t _ (mem_support_iff.mpr h)
  constructor
  · simpa [map_add, Finsupp.weight_single, hne] using hu
  · simpa [map_add, Finsupp.weight_single, hx, hz] using hv

section Dimension

variable {F β : Type*} [Field F] [Fintype β] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem step_sum (c : β → F) (p : β → MvPolynomial σ F) (t : ℕ) :
    (⇑(step x z y a j))^[t] (∑ i, c i • p i) =
      ∑ i, c i • (⇑(step x z y a j))^[t] (p i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.map_smul]

/-- The coefficient equations inside the rectangle suffice at every order.
There is no dependence on the characteristic in this dimension count. -/
theorem jet_kernel {w : σ → ℕ} {A B D : ℕ}
    (hx : w x = 0) (hz : w z = 1) (hy : ∀ i, a i ≤ w (y i))
    (p : β → MvPolynomial σ F)
    (h₁ : ∀ i, Bound (Pi.single x 1) A (p i)) (h₂ : ∀ i, Bound w B (p i))
    (hdim : D * ((A + D * ∑ i, a i) + 1) * (B + 1) < Fintype.card β) (j : ℕ) :
    ∃ c : β → F, (∃ i, c i ≠ 0) ∧ ∀ t < D, ∀ u v : ℕ,
      ((⇑(step x z y a j))^[t] (∑ i, c i • p i)).coeff
        (Finsupp.single x u + Finsupp.single z v) = 0 := by
  let ρ := Fin D × Fin (A + D * (∑ i, a i) + 1) × Fin (B+1)
  let col : β → ρ → F := fun i r =>
    ((⇑(step x z y a j))^[r.1.val] (p i)).coeff
      (Finsupp.single x r.2.1.val + Finsupp.single z r.2.2.val)
  have hdep : ¬ LinearIndependent F col := by
    intro h
    have hc := h.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card] at hc
    exact hdim.not_ge (by simpa [ρ, mul_assoc] using hc)
  obtain ⟨c, hc, hn⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, hn, ?_⟩
  intro t ht u v
  rw [step_sum, coeff_sum]
  by_cases huv : u ≤ A + D * (∑ i, a i) ∧ v ≤ B
  · let r : ρ := (⟨t, ht⟩, ⟨u, Nat.lt_succ_of_le huv.1⟩, ⟨v, Nat.lt_succ_of_le huv.2⟩)
    have hr := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hr
    simp only [coeff_smul]
    exact hr
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_smul]
  suffices h : ((⇑(step x z y a j))^[t] (p i)).coeff
      (Finsupp.single x u + Finsupp.single z v) = 0 by rw [h, smul_zero]
  by_contra he
  obtain ⟨hu, hv⟩ := jet_rectangle hx hz hy (h₁ i) (h₂ i) t u v he
  exact huv ⟨hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht.le) _), hv⟩

end Dimension

section Zeros

variable {F β : Type*} [Field F]

/-- It suffices to check the cleared chain rule on the generators. -/
private theorem chain {g : σ → Polynomial F} {l : Polynomial F}
    {δ : Derivation F (MvPolynomial σ F) (MvPolynomial σ F)}
    (hg : ∀ i, aeval g (δ (X i)) = l * (g i).derivative) (p : MvPolynomial σ F) :
    aeval g (δ p) = l * (aeval g p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [derivation_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, mul_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hg, hp,
      map_mul, aeval_X, Polynomial.derivative_mul]
    ring

private theorem jet_eval {x z : σ} [DecidableEq σ] (hne : z ≠ x)
    {g : σ → Polynomial F} {r : F} (hg : ∀ i, i ≠ x → i ≠ z → (g i).eval r = 0)
    {p : MvPolynomial σ F} (h : ∀ u v, p.coeff
      (Finsupp.single x u + Finsupp.single z v) = 0) :
    (aeval g p).eval r = 0 := by
  change (Polynomial.evalRingHom r) (aeval g p) = 0
  rw [map_aeval]
  apply eval₂Hom_eq_zero
  intro m hm
  by_contra hex
  apply hm
  have he : m = Finsupp.single x (m x) + Finsupp.single z (m z) := by
    ext i
    by_cases hi : i = x
    · simp [hi, hne]
    by_cases hj : i = z
    · simp [hj, Ne.symm hne]
    have hz : m i = 0 := Finsupp.notMem_support_iff.mp
      (fun he => hex ⟨i, he, hg i hi hj⟩)
    simp [hz, Ne.symm hi, Ne.symm hj]
  exact he.symm ▸ h (m x) (m z)

private theorem jet_multiplicity {D : ℕ} {r : F} {g : σ → Polynomial F} {l : Polynomial F}
    {δ : Derivation F (MvPolynomial σ F) (MvPolynomial σ F)}
    (hg : ∀ i, aeval g (δ (X i)) = l * (g i).derivative)
    (hl : l.eval r ≠ 0) (hchar : ∀ i : ℕ, 0 < i → i < D → (i : F) ≠ 0)
    {p : MvPolynomial σ F} (hn : aeval g p ≠ 0)
    (hv : ∀ t < D, (aeval g (δ^[t] p)).eval r = 0) :
    D ≤ (aeval g p).rootMultiplicity r := by
  induction D generalizing p with
  | zero => exact Nat.zero_le _
  | succ D ih =>
    have hr : (aeval g p).IsRoot r := hv 0 (Nat.succ_pos _)
    have hm := (Polynomial.rootMultiplicity_pos hn).mpr hr
    by_contra! ht
    have hnz : (aeval g p).derivative ≠ 0 := by
      intro he
      have hc : D < (aeval g p).rootMultiplicity r := by
        apply Polynomial.lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hn
        · rintro (_|t) _
          · exact hr
          · simp [Function.iterate_succ_apply, he, Polynomial.IsRoot,
              Function.iterate_fixed (Polynomial.derivative_zero (R := F))]
        · exact fun i hi hi0 => mem_nonZeroDivisors_iff_ne_zero.mpr
            (hchar i (Nat.pos_of_ne_zero hi0) (by omega))
      omega
    have hl0 : l ≠ 0 := by intro h; apply hl; rw [h, Polynomial.eval_zero]
    have hnext : aeval g (δ p) ≠ 0 := by rw [chain hg]; exact mul_ne_zero hl0 hnz
    have hlow := ih (fun i hi h => hchar i hi (by omega)) hnext
      (fun t h => hv (t+1) (by omega))
    rw [chain hg, Polynomial.rootMultiplicity_mul (mul_ne_zero hl0 hnz),
      Polynomial.rootMultiplicity_eq_zero (show ¬l.IsRoot r from hl),
      Polynomial.derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hr
        (mem_nonZeroDivisors_iff_ne_zero.mpr (hchar _ hm ht))] at hlow
    omega

/-- A common-zero bound with the linear independence of the substituted
family as an explicit input. It applies also to subsets of the zero set. -/
theorem common_zeros [Fintype β] [DecidableEq σ] {w : σ → ℕ} {A B D N : ℕ}
    (hx : w x = 0) (hz : w z = 1) (hy : ∀ i, a i ≤ w (y i))
    (p : β → MvPolynomial σ F)
    (h₁ : ∀ i, Bound (Pi.single x 1) A (p i)) (h₂ : ∀ i, Bound w B (p i))
    (hdim : D * ((A + D * ∑ i, a i) + 1) * (B + 1) < Fintype.card β)
    (hchar : ∀ i : ℕ, 0 < i → i < D → (i : F) ≠ 0)
    (g : σ → Polynomial F) (l : Polynomial F)
    (hg : ∀ i, aeval g (step (K := F) x z y a j (X i)) = l * (g i).derivative)
    (hind : LinearIndependent F (fun i => aeval g (p i)))
    (hdeg : ∀ i, (aeval g (p i)).natDegree ≤ N)
    (s : Finset F) (hreg : ∀ r ∈ s, l.eval r ≠ 0)
    (hzero : ∀ r ∈ s, ∀ i, i ≠ x → i ≠ z → (g i).eval r = 0) :
    s.card * D ≤ N := by
  classical
  obtain ⟨c, ⟨i, hi⟩, hv⟩ := jet_kernel hx hz hy p h₁ h₂ hdim j
  let P := ∑ i, c i • p i
  have hn : aeval g P ≠ 0 := by
    unfold P
    rw [map_sum]
    simp only [map_smul]
    exact fun he => hi (Fintype.linearIndependent_iff.mp hind c he i)
  have hne : z ≠ x := by rintro rfl; omega
  have hm (r : F) (hr : r ∈ s) : D ≤ (aeval g P).rootMultiplicity r :=
    jet_multiplicity hg (hreg r hr) hchar hn
      (fun t ht => jet_eval hne (hzero r hr) (hv t ht))
  by_cases hd : D = 0
  · simp [hd]
  have hsub : s ⊆ (aeval g P).roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, Polynomial.count_roots]
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero hd) (hm r hr)
  calc
    s.card * D = ∑ _r ∈ s, D := by simp
    _ ≤ ∑ r ∈ s, (aeval g P).roots.count r :=
      sum_le_sum fun r hr => by rw [Polynomial.count_roots]; exact hm r hr
    _ ≤ ∑ r ∈ (aeval g P).roots.toFinset, (aeval g P).roots.count r :=
      sum_le_sum_of_subset hsub
    _ = (aeval g P).roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ (aeval g P).natDegree := Polynomial.card_roots' _
    _ ≤ N := by
      unfold P
      rw [map_sum]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => by
        rw [map_smul]
        exact (Polynomial.natDegree_smul_le _ _).trans (hdeg i)

end Zeros

section Harmonic

variable {F : Type*} [Field F]

/-- Truncated logarithm with constant coefficient zero. -/
def harmonic (F : Type*) [Field F] (j : ℕ) : Polynomial F :=
  ∑ i ∈ range j, Polynomial.C (((i + 1 : ℕ) : F)⁻¹) * Polynomial.X ^ (i+1)

private theorem harmonic_degree : (harmonic F j).natDegree ≤ j := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Polynomial.natDegree_X_pow]
  exact mem_range.mp hi

private theorem harmonic_derivative (hchar : ∀ i : ℕ, 0 < i → i ≤ j → (i : F) ≠ 0) :
    (harmonic F j).derivative = ∑ i ∈ range j, Polynomial.X ^ i := by
  unfold harmonic
  rw [Polynomial.derivative_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc,
    ← map_mul, inv_mul_cancel₀ (hchar (i+1) (by omega) (mem_range.mp hi)),
    map_one, one_mul, Nat.add_sub_cancel]

private theorem euler_power (n : ℕ) :
    Polynomial.X * ((Polynomial.X : Polynomial F) ^ n).derivative =
      (n : Polynomial F) * Polynomial.X ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.derivative_X_pow, Nat.add_sub_cancel, pow_succ, map_natCast]
    ring

private abbrev Slot (ι : Type*) := Option (Option ι)
private abbrev hor : Slot ι := none
private abbrev vert : Slot ι := some none
private abbrev logVar (i : ι) : Slot ι := some (some i)

private def subst (F : Type*) [Field F] (a : ι → ℕ) (j : ℕ) : Slot ι → Polynomial F
  | none => Polynomial.X
  | some none => Polynomial.X ^ j
  | some (some i) => (harmonic F j).comp (Polynomial.X ^ a i)

private def multiplier (F : Type*) [Field F] (a : ι → ℕ) : Polynomial F :=
  Polynomial.X * ∏ i, (1 - Polynomial.X ^ a i)

private theorem harmonic_chain (hchar : ∀ i : ℕ, 0 < i → i ≤ j → (i : F) ≠ 0)
    (s : Slot ι) :
    aeval (subst F a j) (step (K := F) hor vert logVar a j (X s)) =
      multiplier F a * (subst F a j s).derivative := by
  rcases s with _|(_|i)
  · simp [step, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, hor, vert, logVar,
      multiplier, subst]
  · simp [step, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, hor, vert, logVar,
      multiplier, subst]
    rw [mul_comm Polynomial.X, mul_assoc, euler_power]
    ring
  · simp [step, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, hor, vert, logVar,
      multiplier, subst, Pi.single_apply, mul_ite]
    rw [Polynomial.derivative_comp, harmonic_derivative hchar, Polynomial.sum_comp]
    simp only [Polynomial.pow_comp, Polynomial.X_comp]
    rw [← Finset.mul_prod_erase univ (fun r => (1 - Polynomial.X ^ a r : Polynomial F))
      (mem_univ i)]
    have he := euler_power (F := F) (a i)
    have hs := mul_neg_geom_sum ((Polynomial.X : Polynomial F) ^ a i) j
    rw [← pow_mul, mul_comm j, pow_mul, ← hs, ← he]
    ring

private def wt (a : ι → ℕ) : Slot ι → ℕ
  | none => 0
  | some none => 1
  | some (some i) => a i

private def mon {A B : ℕ} (F : Type*) [Field F] (b : Fin A × Fin B × Finset ι) :
    MvPolynomial (Slot ι) F :=
  X hor ^ b.1.val * X vert ^ b.2.1.val * ∏ i ∈ b.2.2, X (logVar i)

/-- The actual substituted monomials whose independence is required. -/
def family (F : Type*) [Field F] (a : ι → ℕ) (j A B : ℕ)
    (b : Fin A × Fin B × Finset ι) : Polynomial F :=
  Polynomial.X ^ b.1.val * (Polynomial.X ^ j) ^ b.2.1.val *
    ∏ i ∈ b.2.2, (harmonic F j).comp (Polynomial.X ^ a i)

omit [Fintype ι] [DecidableEq ι] in
private theorem subst_mon {A B : ℕ} (b : Fin A × Fin B × Finset ι) :
    aeval (subst F a j) (mon F b) = family F a j A B b := by
  simp [mon, family, subst, hor, vert, logVar]

omit [DecidableEq ι] [Fintype ι] in
private theorem mon_weight {A B : ℕ} (b : Fin A × Fin B × Finset ι) (w : Slot ι → ℕ) :
    Bound w (b.1.val * w hor + b.2.1.val * w vert + ∑ i ∈ b.2.2, w (logVar i)) (mon F b) := by
  apply Bound.mul ((Bound.powVar w hor _).mul (Bound.powVar w vert _))
  classical
  generalize b.2.2 = s
  induction s using Finset.induction_on with
  | empty => simpa using Bound.const w (1 : F)
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (Bound.var w (logVar i)).mul ih

omit [DecidableEq ι] in
private theorem family_degree {A B : ℕ} (b : Fin A × Fin B × Finset ι) :
    (family F a j A B b).natDegree ≤ (A-1) + j * ((B-1) + ∑ i, a i) := by
  have hu : b.1.val ≤ A-1 := by omega
  have hv : b.2.1.val ≤ B-1 := by omega
  unfold family
  rw [mul_add, ← add_assoc, ← pow_mul]
  apply Polynomial.natDegree_mul_le.trans
  refine Nat.add_le_add (Polynomial.natDegree_mul_le.trans ?_) ?_
  · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
    exact Nat.add_le_add hu (Nat.mul_le_mul_left _ hv)
  · apply (Polynomial.natDegree_prod_le _ _).trans
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (subset_univ b.2.2))
    apply sum_le_sum
    intro i _
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    exact Nat.mul_le_mul_right _ harmonic_degree

/-- Common zeros of truncated logarithms at several powers. The remaining
linear independence hypothesis is over the given field, at the given length. -/
theorem harmonic_zeros {A B D : ℕ}
    (hchar : ∀ i : ℕ, 0 < i → i ≤ j → (i : F) ≠ 0) (hd : D ≤ j)
    (hdim : D * ((A-1 + D * ∑ i, a i) + 1) * ((B-1 + ∑ i, a i) + 1) <
      A * B * 2 ^ Fintype.card ι)
    (hind : LinearIndependent F (family F a j A B))
    (s : Finset F) (h0 : ∀ r ∈ s, r ≠ 0)
    (h1 : ∀ r ∈ s, ∀ i, r ^ a i ≠ 1)
    (hzero : ∀ r ∈ s, ∀ i, (harmonic F j).eval (r ^ a i) = 0) :
    s.card * D ≤ (A-1) + j * ((B-1) + ∑ i, a i) := by
  refine common_zeros (a := a) (w := wt a) (A := A-1) (B := B-1 + ∑ i, a i) (j := j)
    (x := hor) (z := vert) (y := logVar) rfl rfl (fun _ => le_rfl)
    (mon (A := A) (B := B) F) ?_ ?_ ?_ (fun i hi hi' => hchar i hi (by omega))
    (subst F a j) (multiplier F a) (harmonic_chain hchar) ?_ ?_ s ?_ ?_
  · intro b
    apply (mon_weight b _).mono
    simp [hor, vert, logVar]
    omega
  · intro b
    apply (mon_weight b _).mono
    simp [wt]
    exact Nat.add_le_add (by omega) (sum_le_sum_of_subset (subset_univ b.2.2))
  · simpa [Fintype.card_finset, mul_assoc] using hdim
  · simpa only [subst_mon] using hind
  · intro b
    rw [subst_mon]
    exact family_degree b
  · intro r hr
    rw [multiplier, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
    refine mul_ne_zero (h0 r hr) (prod_ne_zero_iff.mpr ?_)
    intro i _
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
    exact sub_ne_zero.mpr (h1 r hr i).symm
  · rintro r hr (_|(_|i)) hx hz
    · exact (hx rfl).elim
    · exact (hz rfl).elim
    simpa [subst, Polynomial.eval_comp] using hzero r hr i

end Harmonic

section Estimate

variable {F : Type*} [Field F]

/-- Columns truncated modulo X^j. They contain no Z variable. -/
def shortColumn (F : Type*) [Field F] (a : ι → ℕ) (j A : ℕ)
    (b : Fin A × Finset ι) (r : Fin j) : F :=
  ((Polynomial.X : Polynomial F) ^ b.1.val *
    ∏ i ∈ b.2, (harmonic F j).comp (Polynomial.X ^ a i)).coeff r.val

omit [DecidableEq ι] in
/-- Read a relation one block of j coefficients at a time, starting with the
lowest power of Z. The same small independence test works for every B. -/
theorem lift_independence {A : ℕ}
    (hind : LinearIndependent F (shortColumn F a j A)) (B : ℕ) :
    LinearIndependent F (family F a j A B) := by
  classical
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  suffices hs : ∀ v : Fin B, ∀ u t, c (u,v,t) = 0 from fun i => hs i.2.1 i.1 i.2.2
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    suffices eq : ∑ i : Fin A × Finset ι, c (i.1,v,i.2) • shortColumn F a j A i = 0 from
      fun u t => hind (fun i => c (i.1,v,i.2)) eq (u,t)
    funext r
    have he := congrArg (fun p : Polynomial F => p.coeff (r.val + j*v.val)) hc
    have sm (x : F) (p : Polynomial F) (n : ℕ) : (x • p).coeff n = x • p.coeff n := rfl
    simp only [Polynomial.finsetSum_coeff, sm, Polynomial.coeff_zero,
      Fintype.sum_prod_type] at he
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_prod_type]
    refine Eq.trans ?_ he
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single_of_mem v (mem_univ v)]
    · refine sum_congr rfl fun t _ => ?_
      unfold family shortColumn
      simp only [← pow_mul]
      rw [mul_right_comm, Polynomial.coeff_mul_X_pow]
    · intro v' _ hv'
      apply Finset.sum_eq_zero
      intro t _
      rcases lt_or_gt_of_ne hv' with h | h
      · rw [ih v' h, zero_smul]
      · have hl : r.val + j*v.val < j*v'.val := by
          have hh := Nat.mul_le_mul_left j (Nat.succ_le_of_lt (Fin.lt_def.mp h))
          rw [Nat.mul_succ] at hh
          omega
        unfold family
        simp only [← pow_mul]
        rw [mul_right_comm, Polynomial.coeff_mul_X_pow', ite_eq_right hl.not_ge, smul_zero]

/-- Multilinear choice. R is the sum of exponents, and the horizontal
range has one more coefficient than R * D. This makes the count strict. -/
theorem multilinear_estimate {R D : ℕ}
    (hr : ∑ i, a i = R) (hR : 0 < R) (hD : 0 < D)
    (hT : 2 ^ Fintype.card ι = 4 * D) (hj : R * (4 * D)^2 ≤ j)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ j → (i : F) ≠ 0)
    (hind : LinearIndependent F (shortColumn F a j (R * D + 1)))
    (s : Finset F) (h0 : ∀ r ∈ s, r ≠ 0)
    (h1 : ∀ r ∈ s, ∀ i, r ^ a i ≠ 1)
    (hzero : ∀ r ∈ s, ∀ i, (harmonic F j).eval (r ^ a i) = 0) :
    s.card * 2 ^ Fintype.card ι ≤ 9 * j * R := by
  have hDj : 4 * D ≤ j := calc
    4 * D ≤ (4 * D)^2 := Nat.le_self_pow (by decide) _
    _ ≤ R * (4 * D)^2 := Nat.le_mul_of_pos_left _ hR
    _ ≤ j := hj
  have hdim : D * ((R * D + 1 - 1 + D * ∑ i, a i) + 1) *
      ((R-1 + ∑ i, a i) + 1) < (R * D + 1) * R * 2 ^ Fintype.card ι := by
    rw [hr, hT, Nat.add_sub_cancel, show R-1+R+1 = R+R by omega]
    nlinarith [Nat.mul_pos hR hD]
  have hs := harmonic_zeros hchar (by omega : D ≤ j) hdim (lift_independence hind R) s h0 h1 hzero
  rw [hr, Nat.add_sub_cancel] at hs
  rw [hT]
  have hmul := Nat.mul_le_mul_left j (show R-1+R ≤ 2*R by omega)
  nlinarith [Nat.mul_le_mul_right R hDj]

/-- Exact fifth-power estimate, given the orbit bound and two consecutive
scales. H may be the index of the subgroup generated by p modulo q. -/
theorem fifth_power {f T H k j d : ℕ}
    (hj : 0 < j) (hf : 0 < f)
    (hidx : H * f ≤ d)
    (hnext : j < (k+1)^2 * H * (2*T)^2)
    (h : f * T ≤ 9 * j * (k^2 * H)) :
    f^5 < 324 * j * (k+1)^6 * d^3 := by
  have hk := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have hh := Nat.mul_le_mul_left (9*j) (Nat.mul_le_mul_right H hk)
  have hs := Nat.pow_le_pow_left (h.trans hh) 2
  have h0 : 0 < (k+1)^2 * H * (2*T)^2 := hj.trans hnext
  have hH : 0 < H := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h0
  refine Nat.lt_of_mul_lt_mul_right (show _ * T^2 < _ * T^2 from ?_)
  calc
    f^5 * T^2 = (f*T)^2 * f^3 := by ring
    _ ≤ (9*j*((k+1)^2*H))^2 * f^3 := Nat.mul_le_mul_right _ hs
    _ = j * (81*j*(k+1)^4 * H^2 * f^3) := by ring
    _ < ((k+1)^2 * H * (2*T)^2) * (81*j*(k+1)^4 * H^2 * f^3) :=
      Nat.mul_lt_mul_of_pos_right hnext (by positivity)
    _ = 324*j*(k+1)^6*(H*f)^3*T^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hidx 3))

end Estimate

section Orbit

variable {F : Type*} [Field F]

private theorem eval_harmonic_map (τ : F →+* F) (u : F) :
    (harmonic F j).eval (τ u) = τ ((harmonic F j).eval u) := by
  simp [harmonic, Polynomial.eval_finsetSum, map_inv₀]

/-- One zero suffices. For the arithmetic application τ enumerates the
distinct Frobenius conjugates of u, and the powers of u lie over ζ.
The sole polynomial rank test is on the short columns modulo X^j. -/
theorem orbit_bound {R D H d f : ℕ}
    (hr : ∑ i, a i = R) (hR : 0 < R) (hD : 0 < D)
    (hT : 2 ^ Fintype.card ι = 4 * D) (hj : R * (4 * D)^2 ≤ j)
    (hchar : ∀ i : ℕ, 0 < i → i ≤ j → (i : F) ≠ 0)
    (hind : LinearIndependent F (shortColumn F a j (R * D + 1)))
    (hidx : H * f ≤ d) (hf : 0 < f)
    (hsize : R ≤ (Fintype.card ι)^2 * H)
    (hnext : j < (Fintype.card ι + 1)^2 * H * (2 * 2 ^ Fintype.card ι)^2)
    {ζ u : F} (hz : ζ ≠ 1) (hzero : (harmonic F j).eval ζ = 0) (hu : u ≠ 0)
    (hpowers : ∀ i, ∃ σ : F →+* F, u ^ a i = σ ζ)
    (τ : Fin f → (F →+* F)) (hdist : Function.Injective fun r => τ r u) :
    f^5 < 324 * j * (Fintype.card ι + 1)^6 * d^3 := by
  classical
  let s := univ.image (fun r => τ r u)
  have hs : s.card = f := by simp [s, Finset.card_image_of_injective _ hdist]
  have h0 : ∀ r ∈ s, r ≠ 0 := by
    intro r hr'
    obtain ⟨t, _, rfl⟩ := mem_image.mp hr'
    exact fun h => hu ((τ t).injective (by rw [h, map_zero]))
  have h1 : ∀ r ∈ s, ∀ i, r ^ a i ≠ 1 := by
    intro r hr' i
    obtain ⟨t, _, rfl⟩ := mem_image.mp hr'
    obtain ⟨σ, he⟩ := hpowers i
    rw [← map_pow, he]
    exact fun h => hz (σ.injective <| (τ t).injective <| by rw [map_one, map_one, h])
  have h2 : ∀ r ∈ s, ∀ i, (harmonic F j).eval (r ^ a i) = 0 := by
    intro r hr' i
    obtain ⟨t, _, rfl⟩ := mem_image.mp hr'
    obtain ⟨σ, he⟩ := hpowers i
    rw [← map_pow, he, eval_harmonic_map, eval_harmonic_map, hzero, map_zero, map_zero]
  have h := multilinear_estimate hr hR hD hT hj hchar hind s h0 h1 h2
  rw [hs] at h
  exact fifth_power (lt_of_lt_of_le (by positivity) hj) hf hidx hnext
    (h.trans (Nat.mul_le_mul_left _ hsize))

end Orbit

end Yamamura.Research.WeightedHarmonicOrbits
