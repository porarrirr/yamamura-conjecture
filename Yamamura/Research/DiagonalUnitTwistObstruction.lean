module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Arithmetic certificate for the simultaneous diagonal gamma and unit cuts.
Cyclotomic unit identification and exhaustive station products are separate. -/

namespace Yamamura.Research.DiagonalUnitTwistObstruction

/-- Fuelled modular power as in the independent certificate of #467. -/
def modpow (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, e =>
    let b := modpow m a k (e / 2)
    (b * b * (if e % 2 = 0 then 1 else a)) % m

private theorem cast_modpow (m a k e : ℕ) (he : e < 2 ^ k) :
    (modpow m a k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have he' : e = 0 := by simpa using he
    simp [he', modpow]
  | succ k ih =>
    rw [pow_succ] at he
    have hdiv : e/2 < 2^k := by omega
    have hsplit : e = e/2 + e/2 + e%2 := by omega
    simp only [modpow, ZMod.natCast_mod, Nat.cast_mul, ih _ hdiv]
    conv_rhs => rw [hsplit, pow_add, pow_add]
    by_cases hh : e%2=0
    · simp [hh]
    · have ho : e%2=1 := by omega
      simp [ho]

public theorem unit_euler_bits :
    (6792709 : ZMod 67915693)^33957846 = 1 ∧
    (45954473 : ZMod 67915693)^33957846 = -1 ∧
    (27044577 : ZMod 67915693)^33957846 = -1 := by
  have a := cast_modpow 67915693 6792709 26 33957846 (by decide)
  have b := cast_modpow 67915693 45954473 26 33957846 (by decide)
  have c := cast_modpow 67915693 27044577 26 33957846 (by decide)
  change ((6792709 : ℕ) : ZMod 67915693)^33957846 = 1 ∧
    ((45954473 : ℕ) : ZMod 67915693)^33957846 = -1 ∧
    ((27044577 : ℕ) : ZMod 67915693)^33957846 = -1
  rw [← a, ← b, ← c]
  decide

public theorem total_angular_unit :
    (54541366 : ZMod 67915693) * 43337472 * 23607830 * 54164646 =
      (33669152 : ZMod 67915693)^2 := by decide

public theorem strict_quartile :
    6 * 2^25 < 4 * 7137^2 ∧ 4 * 7137^2 < (7 : ℕ)*2^25 := by norm_num

public def plus (x y : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (x.1 ^^ y.1, x.2.1 ^^ y.2.1, x.2.2 ^^ y.2.2)

public def zero : Bool × Bool × Bool := (false,false,false)

public def gammaBits : Bool × Bool × Bool := (true,false,true)
public def unitBits : Bool × Bool × Bool := (true,true,false)
public def dyadicBits : Bool × Bool × Bool := (true,false,true)
public def gammaLow : Bool × Bool × Bool := (true,true,false)
public def unitLow : Bool × Bool × Bool := (true,true,false)

public theorem off_diagonal_residual :
    gammaBits ≠ zero ∧ unitBits ≠ zero ∧ gammaBits ≠ unitBits ∧
    plus gammaBits unitBits = (false,true,true) ∧
    plus (plus dyadicBits gammaLow) gammaBits = (true,true,false) ∧
    plus unitLow unitBits = zero := by decide

public def rot (x : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (x.2.2, x.1, x.2.1)

public def dot (x y : Bool × Bool × Bool) : Bool :=
  (x.1 && y.1) ^^ (x.2.1 && y.2.1) ^^ (x.2.2 && y.2.2)

/-- A single contributing prime cannot disappear from the unit lane
unless its even sign vector is zero, for either one or two odd places. -/
public theorem unit_signature_detected (col v : Bool × Bool × Bool)
    (hn : col ≠ zero) (hf : col ≠ (true,true,true))
    (he : v.1 ^^ v.2.1 ^^ v.2.2 = false)
    (h0 : (dot col v, dot col (rot v), dot col (rot (rot v))) = zero) :
    v = zero := by
  rcases col with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp_all [zero, rot, dot]

end Yamamura.Research.DiagonalUnitTwistObstruction
