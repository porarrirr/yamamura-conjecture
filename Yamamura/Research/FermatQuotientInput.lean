module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.FermatQuotientInput

/-- In `ZMod q²` the scalar `q` squares to zero, the nilpotent structure behind
Fermat-quotient arithmetic modulo `q`. -/
public theorem cast_q_sq_zero (q : ℕ) :
    ((q : ZMod (q ^ 2))) ^ 2 = 0 := by
  have hzero : ((q ^ 2 : ℕ) : ZMod (q ^ 2)) = 0 := CharP.cast_eq_zero (ZMod (q ^ 2)) (q ^ 2)
  have hcast : ((q : ZMod (q ^ 2))) ^ 2 = ((q ^ 2 : ℕ) : ZMod (q ^ 2)) := by
    push_cast
    ring
  rw [hcast, hzero]

/-- The Fermat-quotient product rule in its exact local form: units
`1 + q·u` multiply by adding the quotient coordinates, since the
cross term carries `q² = 0`. This is the algebraic core of
`Q_q(ab) ≡ Q_q(a) + Q_q(b) (mod q)`. -/
public theorem fermat_quotient_addition (q : ℕ) (u v : ZMod (q ^ 2)) :
    (1 + (q : ZMod (q ^ 2)) * u) * (1 + (q : ZMod (q ^ 2)) * v) =
      1 + (q : ZMod (q ^ 2)) * (u + v) := by
  have hexpand : (1 + (q : ZMod (q ^ 2)) * u) * (1 + (q : ZMod (q ^ 2)) * v) =
      1 + (q : ZMod (q ^ 2)) * (u + v) +
        ((q : ZMod (q ^ 2)) * q) * (u * v) := by
    ring
  rw [hexpand]
  have hq2 : ((q : ZMod (q ^ 2))) * q = 0 := by
    rw [← pow_two]
    exact cast_q_sq_zero q
  rw [hq2]
  simp

/-- The Fermat-quotient doubling rule: squaring a unit doubles the quotient
coordinate, the algebraic core of `Q_q(a²) ≡ 2·Q_q(a) (mod q)`. -/
public theorem fermat_quotient_doubling (q : ℕ) (u : ZMod (q ^ 2)) :
    (1 + (q : ZMod (q ^ 2)) * u) ^ 2 = 1 + (q : ZMod (q ^ 2)) * (2 * u) := by
  calc (1 + (q : ZMod (q ^ 2)) * u) ^ 2
      = (1 + (q : ZMod (q ^ 2)) * u) * (1 + (q : ZMod (q ^ 2)) * u) := by ring
    _ = 1 + (q : ZMod (q ^ 2)) * (u + u) := fermat_quotient_addition q u u
    _ = 1 + (q : ZMod (q ^ 2)) * (2 * u) := by ring

/-- The Teichmüller parity input: for `h` odd the sign of the quotient
coordinate is preserved under negation up to sign, `(-1)^h = -1`. -/
public theorem neg_one_pow_odd_part {R : Type*} [Ring R] {h : ℕ} (hh : Odd h) :
    (-1 : R) ^ h = -1 :=
  hh.neg_one_pow

end Yamamura.Research.FermatQuotientInput
