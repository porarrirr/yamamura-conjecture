module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Yamamura.Research.ArbitraryCoreWildRank

open scoped BigOperators

/-- Changing the exponent representative to a prime power multiplies
consecutive auxiliary atoms, rather than losing the private top atom. -/
theorem block_telescopes {G : Type*} [CommGroup G] (f : ℕ → G)
    (s n : ℕ) :
    (∏ k ∈ Finset.range n, f (s+k+1) / f (s+k)) = f (s+n) / f s := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Finset.prod_range_succ, hn]
    change f (s+n) / f s * (f (s+n+1) / f (s+n)) =
      f (s+n+1) / f s
    exact div_mul_div_cancel' _ _ _

/-- One genuine private probe detects the chosen non-empty wild subset,
regardless of which neutral tame packets are also included. -/
theorem private_probe_detects {W T : Type*} [DecidableEq W]
    (ws : Finset W) (ts : Finset T) (u : W) (hu : u ∈ ws) :
    (∑ w ∈ ws, if w=u then (1: ZMod 2) else 0) +
      (∑ _ ∈ ts, (0 : ZMod 2)) = 1 := by
  simp [Finset.sum_ite_eq', hu]

end Yamamura.Research.ArbitraryCoreWildRank
