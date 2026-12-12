module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace Yamamura.Research.HereditaryRamifiedOddSupport

/-- Multiplicities of nontrivial roots and of the identity root under a
ramified inflation. In applications x is the polynomial variable. -/
theorem geom_ramified_factor {R : Type*} [CommRing R] [IsDomain R]
    (p m a : ℕ) [Fact p.Prime] [CharP R p] (x : R) (hx : x ≠ 1) :
    (∑ i ∈ Finset.range (m * p ^ a), x ^ i) =
      (∑ i ∈ Finset.range m, x ^ i) ^ (p ^ a) *
        (x - 1) ^ (p ^ a - 1) := by
  have hp : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos _
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  calc
    _ = x ^ (m * p ^ a) - 1 := geom_sum_mul _ _
    _ = (x ^ m - 1) ^ (p ^ a) := by rw [sub_pow_char_pow (x^m) (1 : R) a (p := p), one_pow, pow_mul]
    _ = _ := by
      rw [← geom_sum_mul, mul_pow, mul_assoc, ← pow_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ p ^ a)]


/-- The prime-field identity removes the tame multiplicity and the
extra identity-root factor, provided that factor is a unit. -/
theorem tame_residue (p a : ℕ) [Fact p.Prime]
    (u v : ZMod p) (hv : v ≠ 0) :
    u ^ (p^a) * v ^ (p^a-1) = u := by
  have hp : 0 < p^a := pow_pos (Fact.out : p.Prime).pos _
  have h : v^(p^a-1) = 1 := by
    apply mul_right_cancel₀ hv
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p^a),
      ZMod.pow_card_pow, one_mul]
  rw [ZMod.pow_card_pow, h, mul_one]

end Yamamura.Research.HereditaryRamifiedOddSupport
