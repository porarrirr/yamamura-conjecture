module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.WieferichLiftInput

/-- In `ZMod q²` the scalar `q` squares to zero. -/
public theorem cast_q_sq_zero (q : ℕ) :
    ((q : ZMod (q ^ 2))) ^ 2 = 0 := by
  have hzero : ((q ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := CharP.cast_eq_zero (ZMod (q ^ 2)) (q ^ 2)
  have hcast : ((q : ZMod (q ^ 2))) ^ 2 = ((q ^ 2 : ℕ) : ZMod (q ^ 2)) := by
    push_cast
    ring
  rw [hcast, hzero]

/-- The principal-unit addition law in `ZMod q²`: the ideal `(q)` has square
zero, so products collapse to first order. -/
public theorem principal_unit_mul (q : ℕ) (a b : ZMod (q ^ 2)) :
    (1 + (q : ZMod (q ^ 2)) * a) * (1 + (q : ZMod (q ^ 2)) * b) =
      1 + (q : ZMod (q ^ 2)) * (a + b) := by
  have hq2 := cast_q_sq_zero q
  calc (1 + (q : ZMod (q ^ 2)) * a) * (1 + (q : ZMod (q ^ 2)) * b)
      = 1 + (q : ZMod (q ^ 2)) * (a + b) + ((q : ZMod (q ^ 2))) ^ 2 * (a * b) := by ring
    _ = 1 + (q : ZMod (q ^ 2)) * (a + b) := by rw [hq2]; ring

/-- Iterating the addition law: principal units exponentiate linearly,
`(1 + qw)^n = 1 + q(nw)` in `ZMod q²`. -/
public theorem principal_unit_pow (q : ℕ) (w : ZMod (q ^ 2)) (n : ℕ) :
    (1 + (q : ZMod (q ^ 2)) * w) ^ n = 1 + (q : ZMod (q ^ 2)) * ((n : ZMod (q ^ 2)) * w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (1 + (q : ZMod (q ^ 2)) * w) ^ (n + 1)
        = (1 + (q : ZMod (q ^ 2)) * w) ^ n * (1 + (q : ZMod (q ^ 2)) * w) := pow_succ _ _
      _ = (1 + (q : ZMod (q ^ 2)) * ((n : ZMod (q ^ 2)) * w)) * (1 + (q : ZMod (q ^ 2)) * w) :=
          congrArg (· * (1 + (q : ZMod (q ^ 2)) * w)) ih
      _ = 1 + (q : ZMod (q ^ 2)) * (((n : ZMod (q ^ 2)) * w) + w) :=
          principal_unit_mul q ((n : ZMod (q ^ 2)) * w) w
      _ = 1 + (q : ZMod (q ^ 2)) * (((n + 1 : ℕ) : ZMod (q ^ 2)) * w) := by
          have heq : ((n : ZMod (q ^ 2)) * w) + w = (((n + 1 : ℕ) : ZMod (q ^ 2)) * w) := by
            push_cast
            ring
          exact congrArg (fun z => 1 + (q : ZMod (q ^ 2)) * z) heq

/-- The Wieferich-lift core: every principal unit `1 + qw` in `ZMod q²` has
order dividing `q`, since `(1 + qw)^q = 1`. This is the algebraic input behind
the universal Wieferich-splitting support `p^(q-1) ≡ 1 (mod q²)` analysis. -/
public theorem principal_unit_pow_q_eq_one (q : ℕ) (w : ZMod (q ^ 2)) :
    (1 + (q : ZMod (q ^ 2)) * w) ^ q = 1 := by
  have h := principal_unit_pow q w q
  rw [h]
  have hq2 := cast_q_sq_zero q
  calc 1 + (q : ZMod (q ^ 2)) * ((q : ZMod (q ^ 2)) * w)
      = 1 + ((q : ZMod (q ^ 2))) ^ 2 * w := by ring
    _ = 1 + 0 := by rw [hq2]; ring
    _ = 1 := add_zero 1

end Yamamura.Research.WieferichLiftInput
