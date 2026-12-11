module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Yamamura.Research.SplitHalfRowCayley

def cayley {K : Type*} [Field K] (z : K) : K := (1-z)/(1+z)

theorem cayley_involutive {K : Type*} [Field K] (z : K) (hz : 1+z ≠ 0)
    (h2 : (2:K) ≠ 0) : cayley (cayley z) = z := by
  unfold cayley
  have hh : 1 + (1-z)/(1+z) = 2/(1+z) := by field_simp; ring
  have hg : 1 - (1-z)/(1+z) = (2*z)/(1+z) := by field_simp; ring
  rw [hh,hg]
  field_simp

theorem separatedSquares {K : Type*} [Field K] (z u : K)
    (hr : u*(1+z)=1-z)
    (hneg : ∀ a : K, a^2 ≠ -1) (htwo : ∀ a : K, a^2 ≠ 2) :
    z^2 ≠ u^2 ∧ (z*u)^2 ≠ 1 := by
  constructor
  · intro h
    have hp : (z-u)*(z+u)=0 := by linear_combination h
    rcases mul_eq_zero.mp hp with hp | hp
    · exact htwo (z+1) (by rw [sub_eq_zero.mp hp |> Eq.symm] at hr; linear_combination hr)
    · have he : u=-z := eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hp)
      rw [he] at hr
      exact hneg z (by linear_combination -hr)
  · intro h
    have hp : (z*u-1)*(z*u+1)=0 := by linear_combination h
    rcases mul_eq_zero.mp hp with hp | hp
    · have he : z*u=1 := sub_eq_zero.mp hp
      exact hneg z (by linear_combination z*hr - (z+1)*he)
    · have he : z*u=-1 := eq_neg_of_add_eq_zero_left hp
      exact htwo (z-1) (by linear_combination z*hr - (1+z)*he)

/-- The two opposite residues of a zero pair are equal under the affine Cayley block. -/
theorem zeroPairPartners {K : Type*} [Field K] (u T A B C D : K)
    (hplus : 1+u ≠ 0) (hminus : 1-u ≠ 0)
    (hC : (1+u)*C = (1+u)*T-A-u*B)
    (hD : (1-u)*D = (1-u)*T-A+u*B)
    (hA : A=0) (hB : B=0) : C=T ∧ D=T := by
  rw [hA,hB] at hC hD
  simp only [mul_zero, sub_zero, add_zero] at hC hD
  exact ⟨mul_left_cancel₀ hplus hC, mul_left_cancel₀ hminus hD⟩

theorem blockProduct {K : Type*} [CommRing K] (u T A B C D : K)
    (hC : (1+u)*C = (1+u)*T-A-u*B)
    (hD : (1-u)*D = (1-u)*T-A+u*B) :
    (1-u^2)*C*D = (T-A)^2-u^2*(T-B)^2 := by
  calc
    (1-u^2)*C*D = ((1+u)*C)*((1-u)*D) := by ring
    _ = _ := by rw [hC,hD]; ring

/-- The finite-dilog terms in two reciprocal coefficients cancel in the weight v². -/
theorem reciprocalWeightedCancellation {K : Type*} [Field K]
    (v a b : K) (_hv : v ≠ 0) (h1 : 1-v ≠ 0) :
    (a+v*b)/(1-v) + v^2*((a+b)/(v*(v-1))) = a := by
  have h2 : v-1 ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h1))
  field_simp
  ring

theorem pairProductAtZeroWeight {K : Type*} [CommRing K] (u A B : K)
    (h : A+u^2*B=0) : A*B = -(u*B)^2 := by
  linear_combination B*h

/-- Inversion alone cannot cancel two independent correction lines. -/
theorem independentCorrectionWeights {K : Type*} [Field K]
    (v w a b : K) (h : v^2 ≠ w^2)
    (hv : a*v^2=b) (hw : a*w^2=b) : a=0 ∧ b=0 := by
  have h0 : a*(v^2-w^2)=0 := by linear_combination hv-hw
  have ha := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr h)
  exact ⟨ha, by simpa [ha] using hv.symm⟩

theorem strictQ3Controls :
    (6 * 2 ^ 8 ≤ 4 * (21 : ℕ) ^ 2 ∧ 4 * (21 : ℕ) ^ 2 < 7 * 2 ^ 8) ∧
      (6 * 2 ^ 16 ≤ 4 * (321 : ℕ) ^ 2 ∧ 4 * (321 : ℕ) ^ 2 < 7 * 2 ^ 16) := by
  decide +kernel

theorem twinFailureArithmetic :
    let n : ℕ := 951^2
    6 * 2^19 ≤ 4*n ∧ 4*n < 7 * 2^19 ∧ 2*n-1=1808801 ∧ 2*n+1=1808803 ∧
      (486654 : ZMod 1808801)^2=374383 ∧
      (442758 : ZMod 1808803)^2=195030 ∧ (6 : ZMod 13)^6=-1 := by decide +kernel

/-- The first omitted shell is a complete geometric block. -/
theorem completeBlock {K : Type*} [Field K] (m : ℕ) (z H : K)
    (hz : z^m=1) (hn : z≠1) :
    (∑ i ∈ Finset.range m, z^i)*H=0 := by
  have h : (∑ i ∈ Finset.range m, z^i)*(z-1)=0 := by
    rw [geom_sum_mul, hz, sub_self]
  rw [(mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn), zero_mul]

theorem inflationAnchorArithmetic :
    ((929942 * 992280 : ℕ) % 1808803 = 188507) ∧
    (1669601 : ZMod 1808803)^904401 = 1 ∧
    (188507 : ZMod 1808803)^904401 = -1 := by decide +kernel

theorem inflatedStrictQ3 :
    let n : ℕ := 904401 * 1808803^10
    6 * 2^227 ≤ 4*n ∧ 4*n < 7*2^227 := by decide +kernel

theorem simultaneousInflatedAnchor :
    let n : ℕ := 904401 * 1808803^94
    6 * 2^1973 ≤ 4*n ∧ 4*n < 7*2^1973 ∧
      2*13^533 ≤ n ∧ n < 3*13^533 ∧ n % 12 = 904401 % 12 := by
  decide +kernel

end Yamamura.Research.SplitHalfRowCayley

open Polynomial BigOperators Finset

namespace Yamamura.Research.SplitHalfRowCayley.Homogeneous
variable {K : Type*} [Field K]

theorem term (i k : ℕ)
    (hunit : ((i : K)+1) ≠ 0)
    (hzero : (2*(k : K)+1) = -(2*((i : K)+1))) :
    derivative (C (((i : K)+1)⁻¹) * (1-X)^(2*(i+1)) * (1+X)^(2*k+1)) =
      C (-4 : K) * (1-X)^(2*i+1) * (1+X)^(2*k) := by
  let a : K[X] := 1-X
  let b : K[X] := 1+X
  have hab : a+b=2 := by dsimp [a,b]; ring
  have ha : derivative a = -1 := by simp [a]
  have hb : derivative b = 1 := by simp [b]
  change derivative (C (((i : K)+1)⁻¹) * a^(2*(i+1)) * b^(2*k+1)) = _
  simp only [derivative_mul, derivative_C, derivative_pow, zero_mul, zero_add, ha, hb,
    Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [hzero, C_neg]
  have he : 2*(i+1)-1=2*i+1 := by omega
  rw [he, Nat.add_sub_cancel_right, show 2*(i+1)=2*i+1+1 by omega,
    pow_succ a, pow_succ b]
  change _ = C (-4 : K) * a^(2*i+1) * b^(2*k)
  have hc : C (((i : K)+1)⁻¹) * C (2*((i : K)+1)) = C (2 : K) := by
    rw [← C_mul]
    congr 1
    field_simp
  calc
    _ = -(C (((i : K)+1)⁻¹) * C (2*((i : K)+1))) * a^(2*i+1) * b^(2*k) * (a+b) := by ring
    _ = _ := by rw [hc,hab]; simp only [map_ofNat, map_neg]; ring

end Yamamura.Research.SplitHalfRowCayley.Homogeneous

namespace Yamamura.Research.SplitHalfRowCayley.Homogeneous
open Polynomial BigOperators Finset
noncomputable def cayleyHom (p n : ℕ) : (ZMod p)[X] :=
  (1+X)^p + ∑ i ∈ range n, C (((i : ZMod p)+1)⁻¹) *
    (1-X)^(2*(i+1)) * (1+X)^(2*(n-1-i)+1)

theorem homDiff (p n : ℕ) [Fact p.Prime] (hn : p=2*n+1) :
    X*(1+X)*derivative (cayleyHom p n) = 2*(X-X^p) := by
  have pz : (p : ZMod p)=0 := ZMod.natCast_self p
  let a : (ZMod p)[X] := 1-X
  let b : (ZMod p)[X] := 1+X
  let S : (ZMod p)[X] := ∑ i ∈ range n, (a^2)^i*(b^2)^(n-1-i)
  have hder : derivative (cayleyHom p n) = (-4)*a*S := by
    unfold cayleyHom
    rw [derivative_add, derivative_pow, pz, C_0, zero_mul, zero_mul, zero_add, derivative_sum]
    dsimp [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hsmall : i+1 < p := by have := Finset.mem_range.mp hi; omega
    have hunit : (i : ZMod p)+1 ≠ 0 := by
      rw [← Nat.cast_succ]
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff (i+1) p).mp hz
      exact (not_le.mpr hsmall) (Nat.le_of_dvd (by omega) hd)
    have he : 2*(n-1-i)+1 + 2*(i+1) = p := by
      have := Finset.mem_range.mp hi
      omega
    have hc := congrArg (fun k : ℕ => (k : ZMod p)) he
    push_cast at hc
    have hzero : 2*((n-1-i : ℕ) : ZMod p)+1 = -(2*((i : ZMod p)+1)) := by
      rw [pz] at hc
      exact eq_neg_of_add_eq_zero_left hc
    rw [term i (n-1-i) hunit hzero]
    change C (-4 : ZMod p)*a^(2*i+1)*b^(2*(n-1-i)) = _
    simp only [map_neg, map_ofNat]
    rw [pow_succ a, pow_mul, pow_mul]
    ring
  have hab : a^2-b^2 = -4*X := by dsimp [a,b]; ring
  have hg : S*(a^2-b^2)=a^(2*n)-b^(2*n) := by
    simpa only [S, pow_mul] using geom_sum₂_mul (a^2) (b^2) n
  change X*b*derivative (cayleyHom p n) = _
  rw [hder]
  calc
    _ = a*b*(S*(a^2-b^2)) := by rw [hab]; ring
    _ = b*a^p-a*b^p := by
      have ha := congrArg (fun j : ℕ => a^j) hn
      have hb := congrArg (fun j : ℕ => b^j) hn
      rw [hg, ha, hb, pow_succ a, pow_succ b]; ring
    _ = _ := by
      dsimp [a,b]
      rw [sub_pow_char, add_pow_char, one_pow]
      ring

end Yamamura.Research.SplitHalfRowCayley.Homogeneous

namespace Yamamura.Research.SplitHalfRowCayley.Homogeneous
open Polynomial BigOperators Finset

noncomputable def negLog (p m : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range m, C (((i : ZMod p)+1)⁻¹) * (-X)^(i+1)

theorem logDiff (p n : ℕ) [Fact p.Prime] (hn : p=2*n+1) :
    X*(1+X)*derivative (negLog p (2*n)) = -(X-X^p) := by
  let z : (ZMod p)[X] := X
  have hder : derivative (negLog p (2*n)) = -(∑ i ∈ range (2*n), (-z)^i) := by
    unfold negLog
    rw [derivative_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hsmall : i+1 < p := by have := Finset.mem_range.mp hi; omega
    have hunit : (i : ZMod p)+1 ≠ 0 := by
      rw [← Nat.cast_succ]
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff (i+1) p).mp hz
      exact (not_le.mpr hsmall) (Nat.le_of_dvd (by omega) hd)
    simp only [derivative_mul, derivative_C, derivative_pow_succ, derivative_neg,
      derivative_X, zero_mul, zero_add]
    have hc : C (((i : ZMod p)+1)⁻¹) * C ((i : ZMod p)+1) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ hunit, C_1]
    change C (((i : ZMod p)+1)⁻¹) * (C ((i : ZMod p)+1) * (-z)^i * -1) = _
    rw [← mul_assoc, ← mul_assoc,hc,one_mul]
    ring
  have hg : (∑ i ∈ range (2*n), (-z)^i) * (1+z) = 1-z^(2*n) := by
    have H := geom_sum_mul_neg (-z) (2*n)
    rw [sub_neg_eq_add, neg_pow, Even.neg_one_pow (even_two_mul n), one_mul] at H
    exact H
  rw [hder]
  change z*(1+z)*(-(∑ i ∈ range (2*n),(-z)^i)) = _
  calc
    _ = -z*((∑ i ∈ range (2*n),(-z)^i)*(1+z)) := by ring
    _ = _ := by
      rw [hg]
      have hh := congrArg (fun m : ℕ => z^m) hn
      change -z*(1-z^(2*n)) = -(z-z^p)
      rw [hh,pow_succ]
      ring

theorem zeroDerivative (p n : ℕ) [Fact p.Prime] (hn : p=2*n+1) :
    derivative (cayleyHom p n + 2*negLog p (2*n))=0 := by
  let z : (ZMod p)[X] := X
  have hnz : z*(1+z) ≠ 0 := by simpa [z] using
    (mul_ne_zero (X_ne_zero : (X : (ZMod p)[X]) ≠ 0)
      (by intro he; have H := congrArg (fun f : (ZMod p)[X] => f.coeff 0) he; simp at H))
  apply (mul_left_cancel₀ hnz)
  simp only [derivative_add, derivative_mul, derivative_ofNat, zero_mul, zero_add,
    mul_zero]
  change z*(1+z)*(derivative (cayleyHom p n)+2*derivative (negLog p (2*n))) = 0
  calc
    _ = z*(1+z)*derivative (cayleyHom p n) + 2*(z*(1+z)*derivative (negLog p (2*n))) := by ring
    _ = _ := by dsimp [z]; rw [homDiff p n hn,logDiff p n hn]; ring
end Yamamura.Research.SplitHalfRowCayley.Homogeneous

namespace Yamamura.Research.SplitHalfRowCayley.Homogeneous
open Polynomial BigOperators Finset

/-- Characteristic-p degree ceiling, adapted from the endpoint argument in #677. -/
theorem charSparse {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X])
    (hdeg : P.natDegree < 2*p) (hder : P.derivative = 0) :
    P = C (P.coeff 0) + C (P.coeff p) * X^p := by
  have hp : Nat.Prime p := Fact.out
  have hf : ∀ j : ℕ, j ≠ 0 → j ≠ p → P.coeff j = 0 := by
    intro j hj hne
    by_cases hlo : j ≤ P.natDegree
    · have hcast : (j : ZMod p) ≠ 0 := by
        intro hc
        obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff j p).mp hc
        have hsmall : j < 2*p := hlo.trans_lt hdeg
        have hk0 : k ≠ 0 := by
          intro hk0
          apply hj
          simp [hk,hk0]
        have hk1 : k ≠ 1 := by
          intro hk1
          apply hne
          simp [hk,hk1]
        have hk2 : 2 ≤ k := by omega
        have hbound : p*2 ≤ p*k := Nat.mul_le_mul_left p hk2
        omega
      have he := congrArg (fun q : (ZMod p)[X] => q.coeff (j-1)) hder
      change P.derivative.coeff (j-1) = (0 : (ZMod p)[X]).coeff (j-1) at he
      rw [coeff_derivative, show j-1+1=j by omega, coeff_zero] at he
      have hc : ((j-1 : ℕ) : ZMod p) + 1 = (j : ZMod p) := by
        have hn : j-1+1=j := by omega
        simpa only [Nat.cast_add, Nat.cast_one] using
          congrArg (fun u : ℕ => (u : ZMod p)) hn
      rw [hc] at he
      exact (mul_eq_zero.mp he).resolve_right hcast
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  ext j
  by_cases j0 : j = 0
  · subst j
    simp [hp.ne_zero.symm]
  · by_cases jp : j = p
    · subst j
      simp [coeff_C, hp.ne_zero]
    · simp [coeff_C, j0,jp,hf j j0 jp]

theorem degreeHom (p n : ℕ) (hn : p=2*n+1) : (cayleyHom p n).natDegree ≤ p := by
  unfold cayleyHom
  have d1 : ((1+X : (ZMod p)[X])^p).natDegree ≤ p := by
    have H : (1+X : (ZMod p)[X]).natDegree ≤ 1 := by
      simpa using (natDegree_add_le_of_le (p := (1 : (ZMod p)[X])) (q := X)
        (show (1 : (ZMod p)[X]).natDegree ≤ 1 by simp) natDegree_X_le)
    simpa using (natDegree_pow_le_of_le p H)
  apply (natDegree_add_le_of_le d1 (n := p) ?_).trans (by simp)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h1 : (1-X : (ZMod p)[X]).natDegree ≤ 1 := by
    simpa using (natDegree_sub_le_of_le (p := (1 : (ZMod p)[X])) (q := X)
      (show (1 : (ZMod p)[X]).natDegree ≤ 1 by simp) natDegree_X_le)
  have h2 : (1+X : (ZMod p)[X]).natDegree ≤ 1 := by
    simpa using (natDegree_add_le_of_le (p := (1 : (ZMod p)[X])) (q := X)
      (show (1 : (ZMod p)[X]).natDegree ≤ 1 by simp) natDegree_X_le)
  have h3 := natDegree_pow_le_of_le (2*(i+1)) h1
  have h4 := natDegree_pow_le_of_le (2*(n-1-i)+1) h2
  have H := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_C (((i : ZMod p)+1)⁻¹)).le h3) h4
  have := Finset.mem_range.mp hi
  omega

theorem degreeLog (p m : ℕ) : (negLog p m).natDegree ≤ m := by
  unfold negLog
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have d1 : (-X : (ZMod p)[X]).natDegree ≤ 1 := by simpa using (natDegree_X_le (R := ZMod p))
  have d2 := natDegree_pow_le_of_le (i+1) d1
  have H := natDegree_mul_le_of_le (natDegree_C (((i : ZMod p)+1)⁻¹)).le d2
  have := Finset.mem_range.mp hi
  omega

theorem inverseSum (p n : ℕ) [Fact p.Prime] (hn : p=2*n+1) (hh : n>0) :
    (∑ i ∈ range (2*n), (((i : ZMod p)+1)⁻¹)) = 0 := by
  let S : ZMod p := ∑ i ∈ range (2*n), (((i : ZMod p)+1)⁻¹)
  have H : S = -S := by
    rw [← Finset.sum_neg_distrib]
    unfold S
    rw [← Finset.sum_range_reflect (fun i => (((i : ZMod p)+1)⁻¹)) (2*n)]
    apply Finset.sum_congr rfl
    intro i hi
    have hsum : (2*n-1-i)+1+(i+1)=p := by have := Finset.mem_range.mp hi; omega
    have hc := congrArg (fun j : ℕ => (j : ZMod p)) hsum
    simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at hc
    have he : ((2*n-1-i : ℕ) : ZMod p)+1 = -((i : ZMod p)+1) :=
      eq_neg_of_add_eq_zero_left hc
    rw [he, inv_neg]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have hp : 2 < p := by omega
    exact (not_le.mpr hp) (Nat.le_of_dvd (by decide) hd)
  have hz : (2 : ZMod p)*S=0 := by linear_combination H
  exact (mul_eq_zero.mp hz).resolve_left h2

/-- Exact polynomial identity, not just equality on scalar residue points. -/
theorem cayleyTransport (p n : ℕ) [Fact p.Prime] (hn : p=2*n+1) (hh : n>0) :
    cayleyHom p n + 2*negLog p (2*n) =
      C (1+∑ i ∈ range n, (((i : ZMod p)+1)⁻¹))*(1+X^p) := by
  let P := cayleyHom p n + 2*negLog p (2*n)
  let c : ZMod p := 1+∑ i ∈ range n, (((i : ZMod p)+1)⁻¹)
  have hdeg : P.natDegree<2*p := by
    change (cayleyHom p n + 2*negLog p (2*n)).natDegree<2*p
    have H : (2*negLog p (2*n)).natDegree ≤ 2*n := by
      simpa using (natDegree_mul_le_of_le (p := (2 : (ZMod p)[X]))
        (show (2 : (ZMod p)[X]).natDegree ≤ 0 by simp) (degreeLog p (2*n)))
    exact (natDegree_add_le_of_le (degreeHom p n hn) H).trans_lt (by omega)
  have hP : P = C (P.coeff 0) + C (P.coeff p)*X^p :=
    charSparse P hdeg (zeroDerivative p n hn)
  have h0 : P.eval 0 = c := by
    simp [P,c,cayleyHom,negLog,eval_finsetSum,pow_succ]
  have hpOdd : Odd p := ⟨n,hn⟩
  have hm : P.eval (-1)=0 := by
    simp [P,cayleyHom,negLog,eval_finsetSum,pow_succ,show p≠0 by omega, inverseSum p n hn hh]
  have hc0 : P.coeff 0=c := P.coeff_zero_eq_eval_zero.trans h0
  have hcp : P.coeff p=c := by
    rw [hP,hc0] at hm
    have hh' : c + -P.coeff p = 0 := by simpa [hpOdd.neg_one_pow] using hm
    linear_combination -hh'
  change P = C c * (1+X^p)
  rw [hP,hc0,hcp,mul_add,mul_one]
end Yamamura.Research.SplitHalfRowCayley.Homogeneous
