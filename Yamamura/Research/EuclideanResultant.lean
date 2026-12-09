module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! An executable coefficient-list evaluator with a proof against the Sylvester resultant. -/

@[expose] public section

open Polynomial

namespace Yamamura.Research.EuclideanResultant

section
variable {K : Type*} [Field K]

theorem resultant_remainder_identity (f g q s : K[X]) (m n d : ℕ)
    (hd : d ≤ m) (hq : q.natDegree+n≤m) (hg : g.natDegree≤n) (hs : s.natDegree≤d)
    (he : f=s+g*q) :
    f.resultant g m n = (-1:K)^(m*n) * (g.coeff n)^(m-d) * g.resultant s n d := by
  rw [he,resultant_add_mul_left _ _ _ _ _ hq hg,
    ← show d+(m-d)=m from Nat.add_sub_of_le hd,resultant_add_left_deg _ _ _ _ _ hs,
    resultant_comm,← mul_assoc, mul_right_comm ((-1:K) ^ (n*(m-d))),← pow_add]
  congr 1
  have h : d + (m-d) = m := Nat.add_sub_of_le hd
  rw [mul_comm d n,← mul_add,add_comm (m-d),h,mul_comm n m,mul_comm]

end

section ListPolynomial

variable {K : Type*} [Field K]

/-- Descending powers. Explicit zero leading coefficients are allowed. -/
noncomputable def polynomial : List K → K[X]
  | [] => 0
  | a :: as => C a * X^as.length + polynomial as

@[simp] theorem polynomial_nil : polynomial ([] : List K)=0 := rfl

theorem polynomial_degree_le (a : List K) :
    (polynomial a).natDegree ≤ a.length-1 := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [polynomial]
    apply natDegree_add_le_of_degree_le
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simpa using ih.trans (Nat.sub_le xs.length 1)

theorem coeff_at_top (a : K) (as : List K) :
    (polynomial (a::as)).coeff as.length=a := by
  cases as with
  | nil => simp [polynomial]
  | cons b bs =>
    have hd := polynomial_degree_le (b::bs)
    rw [polynomial,coeff_add,coeff_C_mul,coeff_X_pow,ite_eq_left rfl,mul_one,
      coeff_eq_zero_of_natDegree_lt (by simpa using hd.trans_lt (Nat.lt_succ_self bs.length)),
      add_zero]

theorem polynomial_natDegree_of_head {a : K} {as : List K} (h : a≠0) :
    (polynomial (a::as)).natDegree = as.length := by
  apply le_antisymm
  · simpa using polynomial_degree_le (a::as)
  · exact le_natDegree_of_ne_zero (by rwa [coeff_at_top])

theorem polynomial_leadingCoeff_of_head {a : K} {as : List K} (h : a≠0) :
    (polynomial (a::as)).leadingCoeff = a := by
  rw [leadingCoeff,polynomial_natDegree_of_head h,coeff_at_top]

theorem polynomial_ne_zero_of_head {a : K} {as : List K} (h : a≠0) :
    polynomial (a::as) ≠ 0 := by
  intro he
  exact h (by simpa [he] using (coeff_at_top a as).symm)

section Trim
variable [DecidableEq K]

/-- Trim high zero coefficients without scanning or copying the remaining suffix. -/
def trim : List K → List K
  | [] => []
  | a::as => if a=0 then trim as else a::as

theorem polynomial_trim (a : List K) : polynomial (trim a)=polynomial a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=0
    · simp [trim,h,polynomial,ih]
    · simp [trim,h]

theorem trim_length_le (a : List K) : (trim a).length ≤ a.length := by
  induction a with
  | nil => simp [trim]
  | cons x xs ih =>
    by_cases h : x=0 <;> simp [trim,h]
    exact ih.trans (Nat.le_succ _)

theorem trim_head_ne_zero {a bs : List K} {b : K} (h : trim a=b::bs) : b≠0 := by
  induction a with
  | nil => simp [trim] at h
  | cons x xs ih =>
    by_cases he : x=0
    · exact ih (by simpa [trim,he] using h)
    · simp [trim,he] at h
      exact h.1 ▸ he

end Trim

theorem polynomial_map_mul (a : List K) (c : K) :
    polynomial (a.map (c * ·)) = C c * polynomial a := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,polynomial,polynomial,List.length_map,ih,C_mul,mul_add,mul_assoc]

theorem polynomial_replicate_zero (k : ℕ) : polynomial (List.replicate k (0:K))=0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,polynomial,ih]

theorem polynomial_append_zero (a : List K) (k : ℕ) :
    polynomial (a ++ List.replicate k 0) = polynomial a*X^k := by
  induction a with
  | nil => simp [polynomial_replicate_zero]
  | cons x xs ih =>
    simp only [List.cons_append,polynomial,List.length_append,List.length_replicate,ih,pow_add]
    ring

/-- Zip the subtraction; the shorter list is padded on its low-degree
end. We also accept an overlong second argument by dropping its tail. -/
def subPad : List K → List K → List K
  | [], _ => []
  | a::as, [] => a::as
  | a::as, b::bs => (a-b)::subPad as bs

@[simp] theorem subPad_length (a b : List K) : (subPad a b).length=a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons a as ih => cases b <;> simp [subPad,ih]

theorem polynomial_subPad (a b : List K) (h : b.length≤a.length) :
    polynomial (subPad a b) = polynomial a - polynomial b*X^(a.length-b.length) := by
  induction a generalizing b with
  | nil =>
    have hb : b=[] := List.length_eq_zero_iff.mp (by simpa using h)
    subst b
    simp [subPad]
  | cons a as ih =>
    cases b with
    | nil => simp [subPad]
    | cons b bs =>
      have hle : bs.length≤as.length := by simpa using h
      simp only [subPad,polynomial,subPad_length,List.length_cons,Nat.add_sub_add_right,ih _ hle,C_sub]
      have hx : (X : K[X])^as.length = X^bs.length * X^(as.length-bs.length) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hx]
      ring



/-- Leading-zero padding leaves a represented polynomial unchanged. -/
theorem polynomial_prepend_zero (a : List K) (k : ℕ) :
    polynomial (List.replicate k 0 ++ a) = polynomial a := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,polynomial,ih]

/-- Align the coefficient lists to add polynomials of different degree. -/
def plus (a b : List K) : List K :=
  let n := max a.length b.length
  subPad (List.replicate (n-a.length) 0 ++ a)
    (List.replicate (n-b.length) 0 ++ b.map (- ·))

theorem polynomial_plus (a b : List K) :
    polynomial (plus a b) = polynomial a + polynomial b := by
  unfold plus
  dsimp only
  have ha : (List.replicate (max a.length b.length-a.length) (0:K) ++ a).length =
      max a.length b.length := by simp
  have hb : (List.replicate (max a.length b.length-b.length) (0:K) ++ b.map (- ·)).length =
      max a.length b.length := by simp
  rw [polynomial_subPad _ _ (by rw [ha,hb]),ha,hb,Nat.sub_self,pow_zero,mul_one,
    polynomial_prepend_zero,polynomial_prepend_zero]
  have hneg : b.map (- ·) = b.map ((-1) * ·) := by simp only [neg_one_mul]
  rw [hneg,polynomial_map_mul,C_neg,C_1,neg_one_mul,sub_neg_eq_add]

/-- Schoolbook multiplication for the proof-producing list implementation. -/
def times : List K → List K → List K
  | [], _ => []
  | a::as, b => plus (b.map (a * ·) ++ List.replicate as.length 0) (times as b)

theorem polynomial_times (a b : List K) :
    polynomial (times a b) = polynomial a * polynomial b := by
  induction a with
  | nil => simp [times]
  | cons a as ih =>
    rw [times,polynomial_plus,polynomial_append_zero,polynomial_map_mul,ih,polynomial]
    ring

/-- Long division performs one cancellation for each extra coefficient.
The divisor is supplied as a leading coefficient and a tail. -/
def remFuel (b : K) (bs : List K) : ℕ → List K → List K
  | 0, f => f
  | _k+1, [] => []
  | k+1, a::as =>
    if bs.length ≤ as.length then
      remFuel b bs k (subPad as (bs.map ((a/b) * ·)))
    else a::as

theorem remFuel_length_lt (b : K) (bs : List K) (fuel : ℕ) (f : List K)
    (hf : f.length≤fuel) :
    (remFuel b bs fuel f).length < (b::bs).length := by
  induction fuel generalizing f with
  | zero =>
    have h : f=[] := List.length_eq_zero_iff.mp (by simpa using hf)
    simp [remFuel,h]
  | succ k ih =>
    cases f with
    | nil => simp [remFuel]
    | cons a as =>
      unfold remFuel
      split
      · apply ih
        simpa using Nat.le_of_succ_le_succ hf
      · simpa using Nat.lt_of_not_ge (by assumption : ¬bs.length ≤ as.length)

private theorem normal_monic (b : K) (bs : List K) (hb : b≠0) :
    (C b⁻¹ * polynomial (b::bs)).Monic := by
  rw [Monic,leadingCoeff_mul,leadingCoeff_C,polynomial_leadingCoeff_of_head hb,inv_mul_cancel₀ hb]

private theorem dvd_cancel_step (b a : K) (bs as : List K)
    (hb : b≠0) (h : bs.length≤as.length) :
    (C b⁻¹ * polynomial (b::bs)) ∣
      polynomial (a::as) - polynomial (subPad as (bs.map ((a/b) * ·))) := by
  refine ⟨C a * X^(as.length-bs.length),?_⟩
  rw [polynomial_subPad _ _ (by simpa using h),polynomial_map_mul,List.length_map]
  simp only [polynomial]
  have hx : (X:K[X])^as.length=X^bs.length * X^(as.length-bs.length) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hx,div_eq_mul_inv,C_mul]
  have hbc : C b⁻¹ * C b = (1 : K[X]) := by rw [← C_mul,inv_mul_cancel₀ hb,C_1]
  linear_combination
    -(C a * (X:K[X])^bs.length * X^(as.length-bs.length)) * hbc

private theorem remFuel_congr (b : K) (bs : List K) (hb : b≠0) (fuel : ℕ) (f : List K) :
    let M := C b⁻¹ * polynomial (b::bs)
    polynomial (remFuel b bs fuel f) %ₘ M = polynomial f %ₘ M := by
  dsimp only
  induction fuel generalizing f with
  | zero => rfl
  | succ k ih =>
    cases f with
    | nil => rfl
    | cons a as =>
      unfold remFuel
      split
      · rw [ih]
        symm
        exact modByMonic_eq_of_dvd_sub (normal_monic b bs hb)
          (dvd_cancel_step b a bs as hb (by assumption))
      · rfl

variable [DecidableEq K]

/-- Executable remainder modulo a polynomial with nonzero leading coefficient. -/
def remainder (b : K) (bs f : List K) : List K :=
  trim (remFuel b bs f.length f)

theorem remainder_correct (b : K) (bs f : List K) (hb : b≠0) (hbs : 0<bs.length) :
    polynomial (remainder b bs f) = polynomial f %ₘ (C b⁻¹ * polynomial (b::bs)) := by
  let R := remFuel b bs f.length f
  let M := C b⁻¹ * polynomial (b::bs)
  have hM : M.Monic := normal_monic b bs hb
  have hdeg : M.natDegree=bs.length := by
    change (C b⁻¹ * polynomial (b::bs)).natDegree = bs.length
    rw [natDegree_C_mul (inv_ne_zero hb),polynomial_natDegree_of_head hb]
  have hlen := remFuel_length_lt b bs f.length f le_rfl
  change R.length < bs.length+1 at hlen
  have hless : (polynomial R).degree < M.degree := by
    apply degree_lt_degree
    rw [hdeg]
    exact (polynomial_degree_le _).trans_lt (by omega)
  have hmod : polynomial R %ₘ M = polynomial R := (modByMonic_eq_self_iff hM).2 hless
  rw [remainder,polynomial_trim,← hmod]
  exact remFuel_congr b bs hb f.length f

theorem remainder_length (b : K) (bs f : List K) :
    (remainder b bs f).length < (b::bs).length :=
  (trim_length_le _).trans_lt (remFuel_length_lt b bs f.length f le_rfl)

theorem remainder_head_ne_zero {b a : K} {bs f as : List K}
    (h : remainder b bs f = a::as) : a≠0 := trim_head_ne_zero h



theorem resultant_list_remainder (b : K) (bs f : List K)
    (hb : b≠0) (hbs : 0<bs.length) (hm : bs.length≤f.length-1) :
    let r := remainder b bs f
    (polynomial f).resultant (polynomial (b::bs)) (f.length-1) bs.length =
      (-1:K)^((f.length-1)*bs.length) * b^(f.length-1-(r.length-1)) *
        (polynomial (b::bs)).resultant (polynomial r) bs.length (r.length-1) := by
  dsimp only
  let m := f.length-1
  let n := bs.length
  let r := remainder b bs f
  let A := polynomial f
  let G := polynomial (b::bs)
  let M := C b⁻¹ * G
  let q := C b⁻¹ * (A /ₘ M)
  have hG : G.natDegree=n := polynomial_natDegree_of_head hb
  have hM : M.Monic := normal_monic b bs hb
  have hdM : M.natDegree=n := by
    change (C b⁻¹ * G).natDegree=n
    rw [natDegree_C_mul (inv_ne_zero hb),hG]
  have hq : q.natDegree+n≤m := by
    change (C b⁻¹ * (A /ₘ M)).natDegree+n≤m
    apply (Nat.add_le_add_right (natDegree_C_mul_le _ _) n).trans
    rw [natDegree_divByMonic A hM,hdM]
    have hA : A.natDegree≤m := polynomial_degree_le f
    omega
  have hd : r.length-1≤m := by
    have hh := remainder_length b bs f
    change r.length < n+1 at hh
    omega
  have hRep : A = polynomial r + G*q := by
    change polynomial f = polynomial (remainder b bs f) + G*q
    rw [remainder_correct b bs f hb hbs]
    have he := modByMonic_add_div A M
    change A %ₘ M + M*(A /ₘ M)=A at he
    change A = A %ₘ M + G*q
    calc
      A = A %ₘ M + M*(A /ₘ M) := he.symm
      _ = A %ₘ M + G*q := by unfold M q; ring
  have he := resultant_remainder_identity A G q (polynomial r) m n (r.length-1)
    hd hq hG.le (polynomial_degree_le r) hRep
  change A.resultant G m n = _ * b^_ * G.resultant (polynomial r) n _
  rw [he,coeff_at_top]

/-- Euclidean resultant for descending, trimmed coefficient lists with
the larger degree first. A degree-zero constant gives a scalar power. -/
def evalCore : ℕ → List K → List K → K
  | 0, _, _ => 0
  | _k+1, f, [] => (0:K)^(f.length-1)
  | _k+1, f, [b] => b^(f.length-1)
  | k+1, f, b::c::cs =>
    let r := remainder b (c::cs) f
    (-1:K)^((f.length-1)*(c::cs).length) * b^(f.length-1-(r.length-1)) *
      evalCore k (b::c::cs) r

theorem evalCore_correct (fuel : ℕ) (f g : List K)
    (hfuel : g.length < fuel)
    (hm : g.length-1≤f.length-1)
    (hg : ∀ b bs, g=b::bs → b≠0) :
    evalCore fuel f g = (polynomial f).resultant (polynomial g) (f.length-1) (g.length-1) := by
  induction fuel generalizing f g with
  | zero => omega
  | succ k ih =>
    cases g with
    | nil =>
      simp only [evalCore,polynomial_nil,List.length_nil,Nat.zero_sub]
      rw [show (0:K[X]) = C (0:K) from (map_zero C).symm]
      simpa only [pow_zero,one_mul] using
        (resultant_C_right (polynomial f) (f.length-1) 0 (0:K)).symm
    | cons b bs =>
      cases bs with
      | nil => simp [evalCore,polynomial]
      | cons c cs =>
        let r := remainder b (c::cs) f
        have hb : b≠0 := hg b _ rfl
        have hlen : r.length < (b::c::cs).length := remainder_length b (c::cs) f
        have hrf : r.length<k := by omega
        have hrm : r.length-1≤(b::c::cs).length-1 := by omega
        change evalCore (k+1) f (b::c::cs) =
          (polynomial f).resultant (polynomial (b::c::cs)) (f.length-1) (c::cs).length
        rw [resultant_list_remainder b (c::cs) f hb (by simp) (by simpa using hm)]
        change _ * _ * evalCore k (b::c::cs) r = _ * _ * _
        rw [ih _ _ hrf hrm (fun a as h => remainder_head_ne_zero h)]
        simp only [List.length_cons,Nat.add_sub_cancel]
        rfl

/-- The normalized evaluator works for either degree order. -/
def eval (f g : List K) : K :=
  let a := trim f
  let b := trim g
  if b.length-1≤a.length-1 then evalCore (b.length+1) a b
  else (-1:K)^((a.length-1)*(b.length-1)) * evalCore (a.length+1) b a

theorem natDegree_trim (f : List K) : (polynomial f).natDegree=(trim f).length-1 := by
  have he := polynomial_trim f
  generalize hh : trim f=b at he ⊢
  cases b with
  | nil => simp [← he]
  | cons b bs =>
    rw [← he,polynomial_natDegree_of_head (trim_head_ne_zero hh)]
    simp

theorem eval_correct (f g : List K) :
    eval f g = (polynomial f).resultant (polynomial g) := by
  unfold eval
  dsimp only
  split
  · rw [evalCore_correct _ _ _ (by omega) (by assumption) (fun b bs hb => trim_head_ne_zero hb),
      polynomial_trim,polynomial_trim,← natDegree_trim,← natDegree_trim]
  · rw [evalCore_correct _ _ _ (by omega) (by omega) (fun b bs hb => trim_head_ne_zero hb),
      polynomial_trim,polynomial_trim,← natDegree_trim,← natDegree_trim,resultant_comm]
    rw [← mul_assoc,← pow_add,mul_comm (polynomial g).natDegree (polynomial f).natDegree,
      ← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]

end ListPolynomial

end Yamamura.Research.EuclideanResultant
