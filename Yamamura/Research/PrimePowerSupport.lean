import Mathlib

namespace Yamamura.Research.PrimePowerSupport

open Polynomial

/-- Candidate: finite root-count step of the rational numerator argument.
    Not yet compiled against the pinned Mathlib. -/
theorem degree_bound_of_distinct_roots {K : Type*} [Field K]
    (P : K[X]) (hP : P ≠ 0) (s : Finset K)
    (hs : ∀ x ∈ s, P.eval x = 0) : s.card ≤ P.natDegree := by
  classical
  have hsub : s ⊆ P.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hs x hx))
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))

/-- Candidate: the degree obstruction contradicts the large relative
    extension degree. -/
theorem large_extension_obstruction (D h : ℕ) (hD : 0 < D)
    (hh : 2 ≤ h) (hdegree : D - 1 ≤ h - 2) :
    D * D < D * h := by
  have hlt : D < h := by omega
  exact Nat.mul_lt_mul_of_pos_left hlt hD

end Yamamura.Research.PrimePowerSupport
