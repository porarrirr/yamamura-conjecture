module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.SplitPairProductCuts

open Finset Polynomial

/-- In a disjoint union of two norm-one packets, the omitted roots carry
the full product. The two packets need not exhaust the roots. -/
theorem complement_carries_full_product {ι K : Type*} [DecidableEq ι] [CommMonoid K]
    (a : ι → K) (S U V : Finset ι) (hU : U ⊆ S) (hV : V ⊆ S)
    (hDisj : Disjoint U V) (h₁ : ∏ j ∈ U, a j = 1)
    (h₂ : ∏ j ∈ V, a j = 1) :
    ∏ j ∈ S \ (U ∪ V), a j = ∏ j ∈ S, a j := by
  have hs : U ∪ V ⊆ S := union_subset hU hV
  have huv : ∏ j ∈ U ∪ V, a j = 1 := by
    rw [prod_union hDisj, h₁, h₂, one_mul]
  simpa [huv] using prod_sdiff (s₁ := U ∪ V) (s₂ := S) (f := a) hs

/-- The same complement at every position along a chain, without dividing
by the chosen exterior eigenvalue. -/
theorem chain_step {K : Type*} [Monoid K] (z : K) (a : ℕ → K)
    (h : ∀ j, a (j+1) = z * a j) (j : ℕ) :
    a j = z^j * a 0 := by
  induction j with
  | zero => simp
  | succ j ih => rw [h, ih, ← mul_assoc, ← pow_succ']

/-- Two disjoint packets give two factors at the same value, so both
the determinant polynomial and its derivative vanish there. -/
theorem double_root_eval {K : Type*} [CommRing K]
    (a : K) (T : K[X]) :
    eval a ((X-C a)^2*T) = 0 ∧ eval a (derivative ((X-C a)^2*T)) = 0 := by
  constructor
  · simp
  · simp [derivative_mul, pow_two]

/-- Once a modular test excludes the surviving cofactor, checking the
removed primes is enough; no complete factorization is required. -/
theorem gcd_cut {p A B S M : ℕ} (hp : p.Prime) (hA : A = S*M)
    (hps : ¬p ∣ S) (h₁ : p ∣ A) (h₂ : p ∣ B) (h₃ : Nat.gcd M B = 1) :
    False := by
  rw [hA] at h₁
  have hpM := (hp.dvd_mul.mp h₁).resolve_left hps
  have h := Nat.dvd_gcd hpM h₂
  rw [h₃] at h
  exact hp.not_dvd_one h

/-- If an eligible prime square divides the upper geometric quotient then
the band budget rules out every excessive depth. -/
theorem geometric_depth_cut (p q b e r G : ℕ) (hp : 1 < p)
    (hb : 2 ≤ b) (hBand : b*p^e ≤ q^2)
    (hDvd : q^2 ∣ G) (hG : 0 < G) (hBound : G < 2*p^r) : e < r := by
  have hd := Nat.le_of_dvd hG hDvd
  by_contra! h
  have hpow : p^r ≤ p^e := Nat.pow_le_pow_right (by omega) h
  have hb' := Nat.mul_le_mul_right (p^e) hb
  have hm := Nat.mul_le_mul_left 2 hpow
  omega


/-- At a prime-to-order scalar, testing the geometric quotient loses
no information from the full order congruence. -/
theorem coprime_geometric_divisibility (q a G : ℕ)
    (hcop : Nat.Coprime (q^2) a) (h : q^2 ∣ a*G) :
    q^2 ∣ G := by
  exact hcop.dvd_of_dvd_mul_left h

/-- If exactly the same degree is found after the second torsion test,
no new primitive-square root can appear. The degree bound here does
not assume irreducibility of the ambient polynomial. -/
theorem no_new_factor_of_equal_natDegree {K : Type*} [Field K]
    {A B : K[X]} (ha : A.Monic) (hb : B.Monic)
    (hd : A ∣ B) (hdeg : A.natDegree = B.natDegree) : A=B := by
  exact (eq_of_monic_of_dvd_of_natDegree_le ha hb hd hdeg.ge).symm


/-- Combine a bounded leading digit, square divisibility of the compact
determinant and the band-height bound. The exponent is deliberately
rounded up, so it uses only natural arithmetic. -/
theorem degree_from_compact_budget (n b p e c D a r : ℕ)
    (hband : n < (b+1)*p^e) (hp : 0 < p) (hB : b+1 ≤ 2^b)
    (hdiv : p^2 ∣ D) (hDpos : 0 < D) (hD : D ≤ 2^(a*c))
    (he : e ≤ 2*r) :
    n < 2^(b+a*c*r) := by
  have hP : p^2 ≤ 2^(a*c) := (Nat.le_of_dvd hDpos hdiv).trans hD
  have hpPow : p^e ≤ p^(2*r) := Nat.pow_le_pow_right hp he
  have hPow := Nat.pow_le_pow_left hP r
  calc
    n < (b+1)*p^e := hband
    _ ≤ 2^b * p^(2*r) := Nat.mul_le_mul hB hpPow
    _ ≤ 2^b * (2^(a*c))^r := by
      rw [pow_mul p]
      exact Nat.mul_le_mul_left _ hPow
    _ = 2^(b+a*c*r) := by rw [← pow_mul, ← pow_add]


/-- In the order-one residue sector there are fewer than A possible
linear coefficients per layer. No size or distribution of primes is used. -/
theorem order_one_shortlist (A b t Q P p n : ℕ)
    (hp : p=1+t*Q) (hn : n=A*P*Q)
    (hcap : P<b) (hband : b*p≤n) : t<A := by
  have hbt : (b*t)*Q < (A*P)*Q := by
    rw [← hn]
    have hlt : b * (t*Q) < b*p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    simpa [Nat.mul_assoc] using hlt.trans_le hband
  have hlt : b*t < A*P := Nat.lt_of_mul_lt_mul_right hbt
  by_contra! ht
  have hge := Nat.mul_le_mul (show P≤b by omega) ht
  rw [Nat.mul_comm P A] at hge
  omega

theorem odd_order_isSquare {K : Type*} [Monoid K]
    (a : K) (j : ℕ) (h : a^(2*j+1)=1) : IsSquare a := by
  refine ⟨a^(j+1), ?_⟩
  rw [← pow_add]
  rw [show j+1+(j+1)=2*j+1+1 by omega, pow_succ, h, one_mul]

/-- For A=9, an order-one candidate in the large-q range has coefficient
2 or 4. Coefficient 2 makes the putative prime divisible by 3.
Coefficient 4 puts the actual Band-2 root -2 in the nonsquare class. -/
theorem nine_times_square_split (q t p : ℕ) (hq : 3 < q)
    (hqodd : q%2=1) (hq3 : q%3≠0) (ht : 0<t) (hte : t%2=0)
    (htB : 2*t<9) (hp : p=1+t*q^2) (hpp : p.Prime) :
    t=4 ∧ p%8=5 ∧ ¬ IsSquare (-2 : ZMod p) := by
  have hts : t=2 ∨ t=4 := by omega
  have hnt : t≠2 := by
    intro h
    have hqm : (q^2)%3=1 := by
      have hc : q%3=1 ∨ q%3=2 := by omega
      rw [Nat.pow_mod]
      rcases hc with h₁|h₂
      · rw [h₁]
      · rw [h₂]
    have h3 : 3∣p := by
      apply Nat.dvd_of_mod_eq_zero
      rw [hp,h,Nat.add_mod,Nat.mul_mod,hqm]
    have h3' := (Nat.dvd_prime hpp).mp h3
    rcases h3' with zz|zz
    · omega
    · simp [h, pow_two] at hp
      nlinarith
  have ht4 := hts.resolve_left hnt
  have hh : (q^2)%2=1 := by rw [Nat.pow_mod, hqodd]
  have hm : p%8=5 := by
    rw [hp, ht4]
    omega
  let _ : Fact p.Prime := ⟨hpp⟩
  refine ⟨ht4,hm,?_⟩
  rw [ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)]
  omega


/-- A nonnegative weighted sum of powers on the closed disk can equal 1
with positive first-power weight only at z=1. -/
theorem eq_one_of_weighted_powers {b : ℕ} (hb : 0<b)
    (a : ℕ → ℝ) (ha : ∀ j<b, 0≤a j) (ha₀ : 0<a 0)
    (hs : ∑ j ∈ range b, a j = 1)
    (z : ℂ) (hz : ‖z‖≤1)
    (hroot : ∑ j ∈ range b, (a j : ℂ)*z^(j+1)=1) : z=1 := by
  by_contra hne
  have hre : z.re<1 := by
    have hle := (Complex.re_le_norm z).trans hz
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · have hnorm : ‖z‖=1 := le_antisymm hz (heq ▸ Complex.re_le_norm z)
      have hsq := Complex.sq_norm_sub_sq_re z
      rw [hnorm,heq] at hsq
      have hzero : z.im=0 := by nlinarith
      exact (hne (Complex.ext heq hzero)).elim
  have hle (j : ℕ) : (z^(j+1)).re≤1 :=
    (Complex.re_le_norm _).trans (by
      rw [Complex.norm_pow]
      exact pow_le_one₀ (norm_nonneg z) hz)
  have hreal := congrArg Complex.re hroot
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.one_re] at hreal
  have hd : (∑ j ∈ range b, a j*(z^(j+1)).re) < ∑ j ∈ range b, a j := by
    apply sum_lt_sum
    · intro j hj
      exact mul_le_of_le_one_right (ha _ (mem_range.mp hj)) (hle j)
    · refine ⟨0,mem_range.mpr hb,?_⟩
      simpa using (mul_lt_mul_of_pos_left hre ha₀)
  linarith

/-- Telescoping identity for the positive coefficient differences, with
the final coefficient followed by zero. -/
theorem difference_identity {K : Type*} [CommRing K]
    (a : ℕ → K) (b : ℕ) (hb : a b=0) (z : K) :
    ∑ j ∈ range b, (a j-a (j+1))*z^(j+1) =
      a 0-(1-z)*(∑ j ∈ range b, a j*z^j) := by
  have htail := (sum_range_succ' (fun j => a j*z^j) b).symm
  have hlast := sum_range_succ (fun j => a j*z^j) b
  simp only [hb,zero_mul,add_zero,pow_zero,mul_one] at hlast htail
  rw [hlast] at htail
  calc
    _ = (∑ j ∈ range b, a j*z^j)*z-∑ j ∈ range b, a (j+1)*z^(j+1) := by
      rw [sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      rw [pow_succ z j]
      ring
    _ = _ := by linear_combination -htail

/-- The harmonic leading polynomial itself has no root in the closed
complex unit disk. This proves the archimedean nonvanishing input to
the compact exterior bounds, not the finite-field bridge. -/
theorem harmonic_root_outside {b : ℕ} (hb : 2≤b) (z : ℂ)
    (h : ∑ j ∈ range b, ((1/((j+1 : ℕ) : ℝ) : ℝ) : ℂ)*z^j=0) : 1<‖z‖ := by
  let a : ℕ → ℝ := fun j => if j<b then 1/((j+1 : ℕ) : ℝ) else 0
  have ha₀ : a 0=1 := by simp [a, show 0<b by omega]
  have ha₁ : a 1=1/2 := by norm_num [a,show 1<b by omega]
  have hab : a b=0 := by simp [a]
  have ha j : 0≤a j := by
    by_cases hj : j<b
    · simp only [a,hj,ite_true]; positivity
    · simp [a,hj]
  have hd j : 0≤a j-a (j+1) := by
    by_cases hj : j+1<b
    · have hj' : j<b := by omega
      simp only [a, hj, hj', ite_true, sub_nonneg]
      apply one_div_le_one_div_of_le
      · exact_mod_cast (by omega : 0<j+1)
      · exact_mod_cast (by omega : j+1≤j+1+1)
    · have hz : a (j+1)=0 := by simp [a,hj]
      simpa [hz] using ha j
  have hd₀ : 0<a 0-a (0+1) := by simp [ha₀,ha₁]; norm_num
  have hs : (∑ j ∈ range b, (a j-a (j+1)))=1 := by
    simpa [ha₀] using difference_identity a b hab 1
  have hsum : (∑ j ∈ range b, (a j : ℂ)*z^j)=0 := by
    rw [← h]
    apply sum_congr rfl
    intro j hj
    simp [a,mem_range.mp hj]
  have hroot := difference_identity (fun j => (a j : ℂ)) b
    (by simp [hab]) z
  simp [hsum,ha₀] at hroot
  by_contra! hz
  have hz1 := eq_one_of_weighted_powers (by omega : 0<b) (fun j => a j-a (j+1))
    (fun j _ => hd j) hd₀ hs z hz (by simpa only [Complex.ofReal_sub] using hroot)
  subst z
  have hreal := congrArg Complex.re hsum
  simp [Complex.re_sum] at hreal
  have hpos : 0<∑ j ∈ range b, a j :=
    sum_pos' (fun j _ => ha j) ⟨0,mem_range.mpr (by omega),by simp [ha₀]⟩
  linarith


/-- A single CRT obstruction excludes a whole progression of roots. -/
theorem linear_candidate_composite (q r t l : ℕ)
    (h : q ≡ r [MOD l]) (hr : (1+t*r^2)%l=0)
    (hl : 1<l) (hbig : l<1+t*q^2) :
    ¬ (1+t*q^2).Prime := by
  intro hp
  have hc : (1+t*q^2) ≡ (1+t*r^2) [MOD l] :=
    (Nat.ModEq.refl 1).add ((Nat.ModEq.refl t).mul (h.pow 2))
  change (1+t*q^2)%l=(1+t*r^2)%l at hc
  have hz : (1+t*q^2)%l=0 := hc.trans hr
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with he | he <;> omega

/-- Explicit progression for every order-one candidate at A=25. -/
theorem check_A25_CRT :
    ([(2,3),(4,13),(6,7),(8,11),(10,19),(12,31)] : List (ℕ×ℕ)).all
      (fun u => 1768767 % u.2 == 0 && (1+u.1*661795^2)%u.2 == 0) = true := by decide

end Yamamura.SplitPairProductCuts
