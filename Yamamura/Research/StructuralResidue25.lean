module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum
public import Mathlib.FieldTheory.Finite.Extension

public noncomputable section

open Polynomial
namespace Yamamura.Research.Residue25
abbrev F := ZMod 751

@[expose] def add (a b : List F) : List F :=
  List.zipWithAll (fun a b => a.getD 0 + b.getD 0) a b

@[expose] def mul (a b : List F) : List F :=
  match a with
  | [] => []
  | c::a => add (b.map (c * ·)) (0::mul a b)

@[expose] def trim : List F → List F
  | [] => []
  | c::a => let r := trim a; if r.isEmpty && c == 0 then [] else c::r

theorem lt_add (a b : List F) : ofCoeffList (add a b) = ofCoeffList a + ofCoeffList b :=
  ofCoeffList_zipWithAll_add a b

theorem lt_mul (a b : List F) : ofCoeffList (mul a b) = ofCoeffList a * ofCoeffList b := by
  induction a with
  | nil => simp [mul, ofCoeffList_nil]
  | cons c a ih =>
    simp only [mul, lt_add, ofCoeffList_map_mul, ofCoeffList_cons, ih, map_zero, zero_add]
    rw [add_mul, mul_assoc]

theorem lt_trim (a : List F) : ofCoeffList (trim a) = ofCoeffList a := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    simp only [trim]
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rw [ofCoeffList_cons, ← ih, h.1, h.2, ofCoeffList_nil, map_zero, mul_zero, add_zero]
    · simp only [ofCoeffList_cons, ih]

theorem mod_step (a b m s r : List F) (H : trim (mul a b) = trim (add (mul m s) r)) :
    ofCoeffList a * ofCoeffList b = ofCoeffList m * ofCoeffList s + ofCoeffList r := by
  replace H := congrArg ofCoeffList H
  simpa only [lt_trim, lt_mul, lt_add] using H

open AdjoinRoot

@[expose] def shift (k : ℕ) (a : List F) : List F := List.replicate k 0 ++ a

theorem lt_shift (k : ℕ) (a : List F) :
    ofCoeffList (shift k a) = X^k * ofCoeffList a := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    rw [shift, List.replicate_succ, List.cons_append, ofCoeffList_zero_cons,
      ← shift, ih, pow_succ', mul_assoc]

@[expose] def reduce (m : List F) : ℕ → List F → List F
  | 0, a => trim a
  | n+1, a =>
    let b := trim a
    if b.length < m.length then b
    else reduce m n (add b (shift (b.length-m.length) (m.map ((-b.getLastD 0) * ·))))

theorem lt_reduce (m : List F) (k : ℕ) (a : List F) :
    AdjoinRoot.mk (ofCoeffList m) (ofCoeffList (reduce m k a)) =
      AdjoinRoot.mk (ofCoeffList m) (ofCoeffList a) := by
  induction k generalizing a with
  | zero => simp [reduce, lt_trim]
  | succ k ih =>
    simp only [reduce]
    split
    · rw [lt_trim]
    · simp only [ih, lt_add, lt_shift, lt_trim, ofCoeffList_map_mul, map_add, map_mul,
        AdjoinRoot.mk_self, mul_zero, add_zero]

@[expose] def reduceAuto (m a : List F) : List F :=
  reduce m a.length a

@[expose] def binPow (m a : List F) : List Bool → List F
  | [] => [1]
  | b::bs =>
    let r := binPow m a bs
    let s := reduceAuto m (mul r r)
    if b then reduceAuto m (mul a s) else s

@[expose] def bitsValue : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * bitsValue bs

theorem lt_binPow (m a : List F) (bs : List Bool) :
    AdjoinRoot.mk (ofCoeffList m) (ofCoeffList (binPow m a bs)) =
      (AdjoinRoot.mk (ofCoeffList m) (ofCoeffList a)) ^ bitsValue bs := by
  induction bs with
  | nil => simp [binPow, bitsValue, ofCoeffList_cons, ofCoeffList_nil]
  | cons b bs ih =>
    have h2 : 2 * bitsValue bs = bitsValue bs + bitsValue bs := by omega
    cases b <;> simp [binPow, bitsValue, reduceAuto, lt_reduce, lt_mul, ih, h2, pow_add]

@[expose] def pBits : List Bool := [true,true,true,true,false,true,true,true,false,true]

theorem pBits_correct : bitsValue pBits = 751 := by decide +kernel

@[expose] def frob (m a : List F) : ℕ → List F
  | 0 => a
  | k+1 => binPow m (frob m a k) pBits

theorem lt_frob (m a : List F) (k : ℕ) :
    AdjoinRoot.mk (ofCoeffList m) (ofCoeffList (frob m a k)) =
      (AdjoinRoot.mk (ofCoeffList m) (ofCoeffList a)) ^ (751 ^ k) := by
  induction k with
  | zero => simp [frob]
  | succ k ih =>
    change AdjoinRoot.mk (ofCoeffList m) (ofCoeffList (binPow m (frob m a k) pBits)) = _
    rw [lt_binPow, pBits_correct, ih, ← pow_mul, ← pow_succ]


def gs : List F := [748,645,108,112,661,1]
def hs : List F := [468,641,231,443,593,381,532,101,734,697,186,522,144,578,108,674,293,1]
def ga : List F := [312,642,746,296,410,472,271,1,196,84,585,373,134,76,302,354,658]
def hb : List F := [684,457,124,75,93]
def res25 : List F := [1,1,376,501,188,601,626,322,94,167,676,478,313,520,161,701,47,486,459,672,338,608,239,98,532,721]

set_option maxRecDepth 5000 in
theorem res25_inv : res25 = 1 :: (List.range' 1 25).map (fun j => (j : F)⁻¹) := by
  decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1000000 in
theorem specFactorList :
  trim res25 = trim (mul (mul (mul (mul [721] [490,1]) [80^2, -160, 1]) gs) hs) := by decide +kernel

theorem specFactor :
  ofCoeffList res25 = ofCoeffList [721] * ofCoeffList [490,1] * ofCoeffList [80^2, -160, 1] *
    ofCoeffList gs * ofCoeffList hs := by
  have h := congrArg ofCoeffList specFactorList
  simpa only [lt_trim, lt_mul] using h

theorem specCoprime :
  IsCoprime (ofCoeffList gs) (ofCoeffList hs) := by
  have hc : trim (add (mul ga gs) (mul hb hs)) = [1] := by decide +kernel
  have h := congrArg ofCoeffList hc
  refine ⟨ofCoeffList ga, ofCoeffList hb, ?_⟩
  simpa [lt_trim, lt_add, lt_mul, ofCoeffList_cons, ofCoeffList_nil] using h

theorem ofCoeffList_X : ofCoeffList ([0,1] : List F) = (X : F[X]) := by
  simp [ofCoeffList_cons, ofCoeffList_nil]

theorem dvd_of_frob_eq_X (m : List F) (k : ℕ) (h : frob m [0,1] k = [0,1]) :
    ofCoeffList m ∣ (X : F[X])^(751^k) - X := by
  apply AdjoinRoot.mk_eq_zero.mp
  have he := lt_frob m [0,1] k
  rw [h, ofCoeffList_X] at he
  rw [map_sub, map_pow, ← he, sub_self]


theorem algEquiv_pow_fixed_of_frob_fixed
    (k : Type*) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {L : Type*} [Field L] [Algebra k L] [Finite L]
    (σ : L ≃ₐ[k] L) (x : L) (d : ℕ) (hx : x ^ (Nat.card k ^ d) = x) :
    (σ^d) x = x := by
  obtain ⟨i, hi⟩ := FiniteField.exists_forall_apply_eq_pow k p L σ
  have hit (n : ℕ) : (σ^n) x = x ^ (Nat.card k ^ (i*n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, hi, ih, ← pow_mul, ← pow_add, Nat.mul_succ]
  have hfix (n : ℕ) : x ^ (Nat.card k ^ (d*n)) = x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  rw [hit, Nat.mul_comm]
  exact hfix i

end Yamamura.Research.Residue25
