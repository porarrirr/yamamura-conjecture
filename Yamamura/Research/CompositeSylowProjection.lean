module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.CompositeSylowProjection

/-- Even ramified fibers leave only the representative-change term. -/
theorem even_fibre_constant (m : ℕ) (h : Even m) (u v : ZMod 2) :
    (m : ZMod 2)*u+v = v := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide,
    zero_mul, zero_mul, zero_add]

/-- An angular word invariant under a nontrivial character shift vanishes. -/
theorem invariant_coefficient_zero {K : Type*} [Field K] {x w : K}
    (h : x*w=w) (hx : x≠1) : w=0 := by
  have H : (x-1)*w=0 := by rw [sub_mul,one_mul,h,sub_self]
  exact (mul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hx)

open Finset in
/-- The finite Fourier projection of a multiplicatively periodic row
    is zero when the character is nontrivial on the period. This
    holds for noncyclic groups as well. -/
theorem finite_character_shift_zero {H K : Type*} [Group H] [Fintype H] [Field K]
    (w psi : H → K) (g : H) (hp : psi g ≠ 1)
    (hpsi : ∀ a b, psi (a*b) = psi a * psi b)
    (hw : ∀ a, w (a*g) = w a) :
    (∑ a : H, w a * psi a) = 0 := by
  have hperm : (∑ a : H, w (a*g) * psi (a*g)) = ∑ a : H, w a * psi a :=
    _root_.Equiv.sum_comp (Equiv.mulRight g) (fun a => w a * psi a)
  have hmul : (∑ a : H, w a * psi a) * psi g = ∑ a : H, w a * psi a := by
    rw [sum_mul, ← hperm]
    apply sum_congr rfl
    intro a ha
    rw [hw, hpsi, mul_assoc]
  exact invariant_coefficient_zero (by simpa [mul_comm] using hmul) hp

open Finset in
/-- The remaining constant from a change of representatives has no
    nontrivial primitive projection. -/
theorem constant_word_zero {K : Type*} [Field K] {x : K} {n : ℕ}
    (hn : x^n=1) (hx : x≠1) : (∑ i ∈ range n, x^i) = 0 := by
  have H := geom_sum_mul x n
  rw [hn, sub_self] at H
  exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hx)

def modExpFuel (a p e : ℕ) : ℕ → ℕ
  | 0 => 1%p
  | k+1 => if e=0 then 1%p else
      let v := modExpFuel a p (e/2) k
      (v*v*(if e%2=0 then 1 else a))%p

theorem modExpFuel_ok (a p e fuel : ℕ) (he : e < 2^fuel) :
    modExpFuel a p e fuel = a^e%p := by
  induction fuel generalizing e with
  | zero =>
    have hz : e=0 := by simpa using he
    subst e
    simp [modExpFuel]
  | succ k ih =>
    by_cases hz : e=0
    · subst e
      simp [modExpFuel]
    have hh : e/2<2^k := by
      rw [pow_succ] at he
      omega
    simp only [modExpFuel,ite_eq_right hz,ih _ hh]
    by_cases hp : e%2=0
    · rw [ite_eq_left hp, mul_one, ← Nat.mul_mod, ← pow_add]
      have h0 : e/2+e/2=e := by omega
      rw [h0]
    · rw [ite_eq_right hp]
      have h0 : e/2+e/2+1=e := by omega
      have hmid : ((a^(e/2)%p)*(a^(e/2)%p))%p =
          (a^(e/2)*a^(e/2))%p := (Nat.mul_mod _ _ _).symm
      calc
        ((a^(e/2)%p)*(a^(e/2)%p)*a)%p =
            ((((a^(e/2)%p)*(a^(e/2)%p))%p)*(a%p))%p :=
          Nat.mul_mod _ _ _
        _ = (((a^(e/2)*a^(e/2))%p)*(a%p))%p := by rw [hmid]
        _ = ((a^(e/2)*a^(e/2))*a)%p := (Nat.mul_mod _ _ _).symm
        _ = a^e%p := by rw [← pow_add, ← pow_succ, h0]

def modExp (a p e : ℕ) : ℕ := modExpFuel a p e 64

theorem modExp_ok (a p e : ℕ) (he : e < 2^64) :
    modExp a p e = a^e%p := modExpFuel_ok a p e 64 he

def factorBit (p d z a : ℕ) : ℕ :=
  (p+1-modExp z p (a%d))%p

/-- A compressed sign word with an even number of factors (the
    denominator is then a square). A list may include an odd kernel. -/
def representativeBits (p d z g L : ℕ) (S : List ℕ) : ℕ :=
  (List.range L).foldl
    (fun w i =>
      let a := modExp g d i
      let u := S.foldl (fun acc s => (acc*factorBit p d z (s*a))%p) 1
      if modExp u p ((p-1)/2) = p-1 then w+2^i else w) 0

def twoRepresentativeBits (p d z s g L : ℕ) : ℕ :=
  representativeBits p d z g L [1,s]

def binaryReduction (x divisor width degree : ℕ) : ℕ :=
  ((List.range width).reverse).foldl
    (fun a i => if a.testBit (i+degree) then a ^^^ (divisor <<< i) else a) x

set_option maxRecDepth 8000 in
example : twoRepresentativeBits 43 21 13 8 4 3 = 4 := by decide

set_option maxRecDepth 8000 in
example : twoRepresentativeBits 2328691 21 179397 8 4 3 = 7 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
example : twoRepresentativeBits 828579319 147 676792889 50 4 21 = 0x12206c := by decide

example : binaryReduction 3 7 1 2 = 3 := by decide
example : binaryReduction 0x12206c 0x1b5b 9 12 = 0x424 := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
example : representativeBits 883 441 780 37 21 [1,148,295,197,50,344] = 0x1dc5e0 := by
  decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
example : representativeBits 434827 441 344725 37 21 [1,148,295,197,50,344] = 0x172c05 := by
  decide

example : binaryReduction (0x1dc5e0 ^^^ 0x172c05) 0x1b5b 9 12 = 0xaf8 := by decide

example : (441*43^28 : ℕ) / 43^29 = 10 := by decide

example : (43:ℕ)*34 = 1462 ∧ (43:ℕ)*33 = 1419 := by decide

end Yamamura.Research.CompositeSylowProjection
