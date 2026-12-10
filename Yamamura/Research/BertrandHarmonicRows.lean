module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

public section

set_option autoImplicit false

namespace Yamamura.Research.BertrandHarmonicRows

open Polynomial Finset

/-- Integer polynomial obtained by clearing the product of the denominators
of one harmonic row. This definition also works after reduction to a field. -/
noncomputable def row {R : Type*} [CommRing R] (m : ℕ) (a : ℕ → R) : R[X] :=
  ∑ j ∈ range m, monomial j (∏ k ∈ (range m).erase j, a k)

theorem row_coeff {R : Type*} [CommRing R] (m j : ℕ) (a : ℕ → R) :
    (row m a).coeff j = if j < m then ∏ k ∈ (range m).erase j, a k else 0 := by
  classical
  simp [row, coeff_monomial, Finsupp.single_apply]

@[simp] theorem row_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (m : ℕ) (a : ℕ → R) :
    (row m a).map φ = row m (fun i ↦ φ (a i)) := by
  simp [row, Polynomial.map_sum, Polynomial.map_monomial, map_prod]

theorem row_degree_le {R : Type*} [CommRing R] (m : ℕ) (a : ℕ → R) :
    (row m a).natDegree ≤ m-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [row_coeff, ite_eq_right (by omega)]

variable {K : Type*} [Field K]

/-- A unique zero denominator leaves one nonzero monomial. -/
theorem row_eq_monomial_of_unique_zero {m h : ℕ} (a : ℕ → K)
    (hh : h < m) (hzero : a h = 0) (hunit : ∀ i < m, i ≠ h → a i ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ row m a = C c * X^h := by
  let c := ∏ k ∈ (range m).erase h, a k
  have hc : c ≠ 0 := prod_ne_zero_iff.mpr fun k hk ↦
    hunit k (mem_range.mp (mem_erase.mp hk).2) (mem_erase.mp hk).1
  refine ⟨c, hc, ?_⟩
  rw [C_mul_X_pow_eq_monomial]
  ext i
  rw [row_coeff, coeff_monomial, Finsupp.single_apply]
  by_cases hi : i = h
  · subst i
    simp [hh, c]
  · rw [ite_eq_right (Ne.symm hi)]
    by_cases hm : i < m
    · rw [ite_eq_left hm]
      have H : h ∈ (range m).erase i := mem_erase.mpr ⟨Ne.symm hi, mem_range.mpr hh⟩
      rw [← mul_prod_erase _ _ H, hzero, zero_mul]
    · exact ite_eq_right hm

theorem row_coeff_ne_zero {m j : ℕ} (a : ℕ → K) (hj : j < m)
    (hunit : ∀ k < m, a k ≠ 0) : (row m a).coeff j ≠ 0 := by
  rw [row_coeff, ite_eq_left hj]
  exact prod_ne_zero_iff.mpr fun k hk ↦ hunit k (mem_range.mp (mem_erase.mp hk).2)

theorem row_degree_eq {m : ℕ} (hm : 0 < m) (a : ℕ → K)
    (hunit : ∀ k < m, a k ≠ 0) : (row m a).natDegree = m-1 :=
  natDegree_eq_of_le_of_coeff_ne_zero (row_degree_le _ _)
    (row_coeff_ne_zero _ (by omega) hunit)

/-- Exact fixed-size Sylvester value when the first row drops to a monomial
but the second retains its degree. Nominal degrees are important here. -/
theorem resultant_monomial_fixed (g : K[X]) {m n h : ℕ} (hh : h ≤ m)
    (hn : g.natDegree ≤ n) (c : K) :
    (C c * X^h).resultant g m n =
      (-1)^(n*(m-h)) * g.coeff n^(m-h) * (c^n * g.coeff 0^h) := by
  have hdeg : (C c * X^h : K[X]).natDegree ≤ h :=
    natDegree_C_mul_le _ _ |>.trans (by simp)
  rw [← Nat.add_sub_of_le hh, resultant_add_left_deg _ _ _ _ _ hdeg,
    resultant_C_mul_left, resultant_X_pow_left _ _ _ hn]
  simp

/-- Reduction at a prime witnessing a unique denominator leaves the
integer row resultant nonzero, even if the first row loses degree. -/
theorem bertrand_pair_nonzero_mod {Q ma mb h : ℕ} [Fact Q.Prime]
    (a b : ℕ → ℤ) (hh : h < ma) (hmb : 0 < mb)
    (ha : (a h : ZMod Q) = 0)
    (hua : ∀ i < ma, i ≠ h → (a i : ZMod Q) ≠ 0)
    (hub : ∀ i < mb, (b i : ZMod Q) ≠ 0) :
    (((row ma a).resultant (row mb b) (ma-1) (mb-1) : ℤ) : ZMod Q) ≠ 0 := by
  change Int.castRingHom (ZMod Q) _ ≠ 0
  rw [← resultant_map_map, row_map, row_map]
  change (row ma (fun i ↦ (a i : ZMod Q))).resultant
    (row mb (fun i ↦ (b i : ZMod Q))) (ma-1) (mb-1) ≠ 0
  obtain ⟨c,hc,hmon⟩ := row_eq_monomial_of_unique_zero
    (fun i ↦ (a i : ZMod Q)) hh ha hua
  rw [hmon, resultant_monomial_fixed _ (by omega) (row_degree_le _ _) c]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (row_coeff_ne_zero _ (by omega) hub))) (mul_ne_zero
    (pow_ne_zero _ hc) (pow_ne_zero _ (row_coeff_ne_zero _ hmb hub)))

/-- At a candidate prime all row denominators are units. A common root,
even in an extension field, kills the same fixed-size integer resultant. -/
theorem pair_zero_of_common_root {ma mb : ℕ} (hma : 0 < ma) (hmb : 0 < mb)
    (φ : ℤ →+* K) (a b : ℕ → ℤ) (y : K)
    (hua : ∀ i < ma, φ (a i) ≠ 0) (hub : ∀ i < mb, φ (b i) ≠ 0)
    (ha : (row ma (fun i ↦ φ (a i))).eval y = 0)
    (hb : (row mb (fun i ↦ φ (b i))).eval y = 0) :
    φ ((row ma a).resultant (row mb b) (ma-1) (mb-1)) = 0 := by
  rw [← resultant_map_map, row_map, row_map, ← row_degree_eq hma _ hua,
    ← row_degree_eq hmb _ hub]
  apply resultant_eq_zero_iff.mpr
  refine ⟨Or.inl ?_, ?_⟩
  · have h := row_coeff_ne_zero (j := 0) _ hma hua
    intro H
    rw [H, coeff_zero] at h
    exact h rfl
  · rintro ⟨f,g,e⟩
    have e' := congrArg (eval y) e
    rw [eval_add, eval_mul, eval_mul, ha, hb, mul_zero, mul_zero, zero_add, eval_one] at e'
    exact zero_ne_one e'

/-- Bertrand gives a prime that divides exactly one of the denominators
1 through b, without assuming anything about a probe prime p>b. -/
theorem exists_unique_middle_prime {b : ℕ} (hb : 2 ≤ b) :
    ∃ Q : ℕ, Q.Prime ∧ b < 2*Q ∧ Q ≤ b ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ b → Q ∣ k → k = Q := by
  obtain ⟨Q, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul
    (n := b/2) (by omega)
  refine ⟨Q, hp, by omega, by omega, ?_⟩
  intro k hk1 hkb hqk
  obtain ⟨v,hv⟩ := hqk
  have hv1 : 1 ≤ v := by
    by_contra! h
    have : v = 0 := by omega
    simp [this] at hv
    omega
  have hv2 : v < 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left Q h
    omega
  have : v = 1 := by omega
  simp [hv, this]

/-- Number of nonempty coefficients in the positive-index row. -/
def rowLength (b t i : ℕ) : ℕ := (b-i)/t + 1

/-- Clear the denominator product in the i-th row of the actual leading
harmonic polynomial. Rows are indexed from 1 to t. -/
noncomputable def harmonicRow (b t i : ℕ) : ℤ[X] :=
  row (rowLength b t i) (fun j ↦ (i+t*j : ℕ))

private theorem rowLength_iff {b t i j : ℕ} (ht : 0 < t) (hi : i ≤ b) :
    j < rowLength b t i ↔ i+t*j ≤ b := by
  rw [rowLength, Nat.lt_succ_iff, Nat.le_div_iff_mul_le ht, mul_comm j t]
  omega

/-- Even with one extra order polynomial, the entire parameter test
fits below the leading digit, hence below every candidate prime. -/
theorem harmonic_parameter_budget {b t i : ℕ} (hi : 1 ≤ i) (hib : i ≤ b) :
    (rowLength b t i - 1)*(t-1) < b := by
  simp only [rowLength, Nat.add_sub_cancel]
  exact lt_of_le_of_lt
    ((Nat.mul_le_mul_left _ (Nat.sub_le t 1)).trans (Nat.div_mul_le_self _ _))
    (by omega)

/-- In every nontrivial row configuration, there is a nonzero integral
two-row resultant. This does not require a small leading digit relative to t. -/
theorem exists_nonzero_harmonic_pair {b t : ℕ} (ht : 2 ≤ t) (htb : t ≤ b) :
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ t ∧ 1 ≤ j ∧ j ≤ t ∧ i ≠ j ∧
      (harmonicRow b t i).resultant (harmonicRow b t j)
          (rowLength b t i - 1) (rowLength b t j - 1) ≠ 0 := by
  obtain ⟨Q, hp, _, hQb, hu⟩ := exists_unique_middle_prime (ht.trans htb)
  let _ : Fact Q.Prime := ⟨hp⟩
  let i := (Q-1)%t+1
  let h := (Q-1)/t
  let j := if i=1 then 2 else 1
  have ht0 : 0 < t := by omega
  have hi0 : 1 ≤ i := by dsimp [i]; omega
  have hit : i ≤ t := Nat.succ_le_of_lt (Nat.mod_lt _ ht0)
  have hj0 : 1 ≤ j := by dsimp [j]; split <;> omega
  have hjt : j ≤ t := by dsimp [j]; split <;> omega
  have hij : i ≠ j := by dsimp only [j]; split <;> omega
  have hQ : i+t*h=Q := by
    have H := Nat.div_add_mod (Q-1) t
    have hp0 := hp.pos
    dsimp [i,h]
    omega
  have hib := hit.trans htb
  have hjb := hjt.trans htb
  have hx : h < rowLength b t i := (rowLength_iff ht0 hib).2 (hQ ▸ hQb)
  refine ⟨i,j,hi0,hit,hj0,hjt,hij,?_⟩
  intro H
  have hz := bertrand_pair_nonzero_mod (Q := Q) (ma := rowLength b t i) (mb := rowLength b t j)
    (fun k ↦ (i+t*k : ℕ)) (fun k ↦ (j+t*k : ℕ)) hx
    (by unfold rowLength; exact Nat.succ_pos _)
    (by rw [Int.cast_natCast,hQ]; exact ZMod.natCast_self Q)
    (by
      intro k hk hkh
      rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
      intro Hq
      have Hk := hu (i+t*k) (by omega) ((rowLength_iff ht0 hib).1 hk) Hq
      apply hkh
      exact Nat.eq_of_mul_eq_mul_left ht0 (by omega))
    (by
      intro k hk
      rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
      intro Hq
      have Hk := hu (j+t*k) (by omega) ((rowLength_iff ht0 hjb).1 hk) Hq
      have Hmod := congrArg (fun u : ℕ ↦ u % t) (Hk.trans hQ.symm)
      have hcalc (a k : ℕ) : (a + t*k) % t = a % t := by
        simp [Nat.add_mod]
      rw [hcalc,hcalc] at Hmod
      have hi' : (i-1) < t := by omega
      have hj' : (j-1) < t := by omega
      have H' := congrArg (fun u : ℕ ↦ (u+t-1)%t) Hmod
      have hmod (u : ℕ) (hu0 : 1 ≤ u) :
          ((u%t)+t-1)%t = (u-1)%t := by
        rw [show (u%t)+t-1 = (u%t)+(t-1) by omega, Nat.mod_add_mod]
        rw [show u+(t-1) = (u-1)+t by omega, Nat.add_mod_right]
      rw [hmod j hj0,hmod i hi0, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hi'] at H'
      exact hij (by omega))
  change (((harmonicRow b t i).resultant (harmonicRow b t j)
      (rowLength b t i-1) (rowLength b t j-1) : ℤ) : ZMod Q) ≠ 0 at hz
  exact hz (by rw [H, Int.cast_zero])

/-- With one degree preserved, padding the other polynomial keeps the
coprimality test exact. -/
theorem resultant_padded_right_eq_zero_iff (f g : K[X]) {n : ℕ}
    (hf : f ≠ 0) (hn : g.natDegree ≤ n) :
    f.resultant g f.natDegree n = 0 ↔ ¬ IsCoprime f g := by
  rw [← Nat.add_sub_of_le hn, resultant_add_right_deg _ _ _ _ _ le_rfl]
  have hc : f.coeff f.natDegree ≠ 0 := by
    rw [← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hf
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hc), resultant_eq_zero_iff]
  simp [hf]

/-- Avoid all roots of all specializing polynomials with one parameter.
This is the finite-root bound behind the mixed-row resultant certificate. -/
theorem exists_avoiding_parameter (Z S : Finset K) (E : K → K[X]) (d : ℕ)
    (hE : ∀ z ∈ Z, E z ≠ 0 ∧ (E z).natDegree ≤ d)
    (hsize : Z.card*d < S.card) :
    ∃ u ∈ S, ∀ z ∈ Z, (E z).eval u ≠ 0 := by
  classical
  let bad := Z.biUnion fun z ↦ (E z).roots.toFinset
  have hcard : bad.card ≤ Z.card*d := by
    calc
      bad.card ≤ ∑ z ∈ Z, ((E z).roots.toFinset).card := card_biUnion_le
      _ ≤ ∑ _z ∈ Z, d := sum_le_sum fun z hz ↦
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans (hE z hz).2
      _ = Z.card*d := by simp
  have hnot : ¬ S ⊆ bad := fun hs ↦ (Nat.not_lt_of_ge (card_le_card hs)) (hcard.trans_lt hsize)
  simp only [Finset.subset_iff, not_forall] at hnot
  obtain ⟨u, hu, hgood⟩ := hnot
  refine ⟨u,hu,fun z hz H ↦ hgood ?_⟩
  apply mem_biUnion.mpr
  refine ⟨z,hz,Multiset.mem_toFinset.mpr ?_⟩
  exact (mem_roots (hE z hz).1).mpr H

/-- A one-parameter family of linear combinations, with powers of the
parameter as coefficients. -/
noncomputable def mixed (k : ℕ) (B : ℕ → K[X]) (u : K) : K[X] :=
  ∑ j ∈ range k, C (u^j) * B j

/-- Simultaneous zero of a finite row system is equivalent to vanishing of
every tested mixed resultant, once the parameter set is large enough.
The anchor may be split in any extension field. -/
theorem mixed_resultants_test (f : K[X]) (hf : f ≠ 0) (hs : f.Splits)
    (S : Finset K) {k n : ℕ} (hk : 0 < k) (B : ℕ → K[X])
    (hB : ∀ j < k, (B j).natDegree ≤ n)
    (hS : f.natDegree*(k-1) < S.card) :
    (∀ u ∈ S, f.resultant (mixed k B u) f.natDegree n = 0) ↔
      ∃ z ∈ f.roots, ∀ j < k, (B j).eval z = 0 := by
  classical
  let E : K → K[X] := fun z ↦ ∑ j ∈ range k, monomial j ((B j).eval z)
  have hEeval (u z : K) : (E z).eval u = (mixed k B u).eval z := by
    simp [E, mixed, eval_finsetSum, eval_monomial, mul_comm]
  have hdegree (u : K) : (mixed k B u).natDegree ≤ n :=
    natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (natDegree_C_mul_le _ _).trans (hB j (mem_range.mp hj))
  have hbound (z : K) : (E z).natDegree ≤ k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le ((B j).eval z)).trans (by
      have := mem_range.mp hj
      omega)
  have hcoeff (z : K) (j : ℕ) (hj : j < k) : (E z).coeff j = (B j).eval z := by
    simp [E, coeff_monomial, Finsupp.single_apply, hj]
  have hR (u : K) : f.resultant (mixed k B u) f.natDegree n = 0 ↔
      ∃ z ∈ f.roots, (mixed k B u).eval z = 0 := by
    rw [resultant_eq_prod_eval _ _ _ (hdegree u) hs, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf)),
      Multiset.prod_eq_zero_iff, Multiset.mem_map]
  constructor
  · intro H
    by_contra! hc
    let Z := f.roots.toFinset
    have hE (z : K) (hz : z ∈ Z) : E z ≠ 0 ∧ (E z).natDegree ≤ k-1 := by
      refine ⟨?_, hbound z⟩
      intro hz0
      obtain ⟨j,hj,hj'⟩ := hc z (Multiset.mem_toFinset.mp hz)
      exact hj' (by rw [← hcoeff z j hj, hz0, coeff_zero])
    have hcard : Z.card*(k-1) < S.card :=
      (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' _))).trans_lt hS
    obtain ⟨u,hu,havoid⟩ := exists_avoiding_parameter Z S E (k-1) hE hcard
    obtain ⟨z,hz,hz0⟩ := (hR u).mp (H u hu)
    exact havoid z (Multiset.mem_toFinset.mpr hz) ((hEeval u z).trans hz0)
  · rintro ⟨z,hz,hj⟩ u _
    apply (hR u).mpr
    refine ⟨z,hz,?_⟩
    simp only [mixed, eval_finsetSum, eval_mul, eval_C]
    exact sum_eq_zero fun j hj' ↦ by rw [hj j (mem_range.mp hj'), mul_zero]

private theorem eval_row_one {R : Type*} [CommRing R] (m : ℕ) (a : ℕ → R) :
    (row m a).eval 1 = ∑ j ∈ range m, ∏ k ∈ (range m).erase j, a k := by
  simp [row, eval_finsetSum, eval_monomial]

/-- Above the short-band threshold it is false that the row polynomials
never have a common root: this one is exactly the identity. -/
theorem identity_row_control :
    (row 4 (fun j ↦ ((1+3*j : ℕ) : ZMod 11))).eval 1 = 0 ∧
    (row 3 (fun j ↦ ((2+3*j : ℕ) : ZMod 11))).eval 1 = 0 ∧
    (row 3 (fun j ↦ ((3+3*j : ℕ) : ZMod 11))).eval 1 = 0 := by
  simp only [eval_row_one]
  decide +kernel

/-- The countercheck for the single-pair filter occurs at a genuine
odd square in the strict third binary quartile. -/
theorem strict_Q3_control :
    let n : ℕ := 170829^2
    9 ∣ n ∧ ¬ 1429 ∣ n ∧ 6*2^34 ≤ 4*n ∧ 4*n < 7*2^34 ∧
      10*1429^3 ≤ n ∧ n < 11*1429^3 := by decide

end Yamamura.Research.BertrandHarmonicRows
