module

public import Yamamura.Research.BandResultantCompression
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.MonicListRemainder

open Polynomial BandResultantCompression
variable {K : Type*} [CommRing K]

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
    · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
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
def remFuel (bs : List K) : ℕ → List K → List K
  | 0, f => f
  | _k+1, [] => []
  | k+1, a::as =>
    if bs.length ≤ as.length then
      remFuel bs k (subPad as (bs.map (a * ·)))
    else a::as

theorem remFuel_length_lt (bs : List K) (fuel : ℕ) (f : List K)
    (hf : f.length≤fuel) :
    (remFuel bs fuel f).length < (1::bs).length := by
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

theorem polynomial_map {S : Type*} [CommRing S] (f : K →+* S) (a : List K) :
    polynomial (a.map f)=(polynomial a).map f := by
  induction a with
  | nil => simp [polynomial]
  | cons x xs ih =>
    simp only [List.map_cons,polynomial,List.length_map,ih,Polynomial.map_add,
      Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]

private theorem dvd_cancel (a : K) (bs as : List K) (h : bs.length≤as.length) :
    polynomial (1::bs) ∣ polynomial (a::as) - polynomial (subPad as (bs.map (a * ·))) := by
  refine ⟨C a * X^(as.length-bs.length),?_⟩
  rw [polynomial_subPad _ _ (by simpa using h),polynomial_map_mul,List.length_map]
  simp only [polynomial,C_1,one_mul]
  have hx : (X:K[X])^as.length=X^bs.length*X^(as.length-bs.length) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hx]
  ring

variable [Nontrivial K]

theorem monic_head (bs : List K) : (polynomial (1::bs)).Monic := polynomial_leadingCoeff_of_head one_ne_zero

private theorem remFuel_congr (bs : List K) (fuel : ℕ) (f : List K) :
    polynomial (remFuel bs fuel f) %ₘ polynomial (1::bs) =
      polynomial f %ₘ polynomial (1::bs) := by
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
        exact modByMonic_eq_of_dvd_sub (monic_head bs) (dvd_cancel a bs as (by assumption))
      · rfl

variable [DecidableEq K]

/-- Monic remainder by exact coefficient cancellation over any
commutative ring, including ZMod at prime-power precision. -/
def remainder (bs f : List K) : List K := trim (remFuel bs f.length f)

omit [Nontrivial K] in theorem remainder_length (bs f : List K) : (remainder bs f).length < bs.length+1 := by
  exact (trim_length_le _).trans_lt (remFuel_length_lt _ _ _ le_rfl)

theorem remainder_correct (bs f : List K) (hbs : 0<bs.length) :
    polynomial (remainder bs f) = polynomial f %ₘ polynomial (1::bs) := by
  let R := remFuel bs f.length f
  let M := polynomial (1::bs)
  have hM : M.Monic := monic_head bs
  have hdeg : M.natDegree=bs.length := polynomial_natDegree_of_head one_ne_zero
  have hlen : R.length<bs.length+1 := remFuel_length_lt _ _ _ le_rfl
  have hless : (polynomial R).degree < M.degree := by
    apply degree_lt_degree
    rw [hdeg]
    exact (polynomial_degree_le _).trans_lt (by omega)
  have hmod : polynomial R %ₘ M = polynomial R := (modByMonic_eq_self_iff hM).2 hless
  rw [remainder,polynomial_trim,← hmod]
  exact remFuel_congr bs f.length f

def step (bs : List K) (b : Bool) (z : List K × List K) : List K × List K :=
  let a := remainder bs (times z.1 z.1)
  let s := remainder bs (plus z.2 (times z.1 z.2))
  if b then (remainder bs (times a [1,0]), remainder bs (plus s a)) else (a,s)

def fastLists (bs : List K) (n : ℕ) : List K × List K :=
  Nat.binaryRec (remainder bs [1],[]) (fun b _ z => step bs b z) n

noncomputable def represent (z : List K × List K) : K[X] × K[X] :=
  (polynomial z.1,polynomial z.2)

private theorem represent_step (bs : List K) (b : Bool) (z : List K × List K)
    (hbs : 0<bs.length) :
    represent (step bs b z) = BandResultantCompression.step (polynomial (1::bs)) b (represent z) := by
  cases b <;> simp [represent,step,BandResultantCompression.step,remainder_correct _ _ hbs,
    polynomial_times,polynomial_plus,polynomial]

theorem represent_fast (bs : List K) (hbs : 0<bs.length) (n : ℕ) :
    represent (fastLists bs n) = fast (polynomial (1::bs)) n := by
  induction n using Nat.binaryRec' with
  | zero => simp [represent,fastLists,fast,remainder_correct _ _ hbs,polynomial]
  | bit b n hb ih =>
    have he : fastLists bs (n.bit b)=step bs b (fastLists bs n) := by
      unfold fastLists
      exact Nat.binaryRec_eq b n (Or.inr hb)
    rw [he,represent_step _ _ _ hbs,ih,fast_bit]

end Yamamura.Research.MonicListRemainder
