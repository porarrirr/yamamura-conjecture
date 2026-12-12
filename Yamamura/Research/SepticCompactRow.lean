module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace Yamamura.Research.SepticCompactRow

def cofactor {I K : Type*} [DecidableEq I] [CommMonoid K]
    (H : Finset I) (b : I → K) (i : I) : K :=
  ∏ j ∈ H.erase i, b j

theorem vanish_other_cofactor {I K : Type*} [DecidableEq I] [CommSemiring K]
    (H : Finset I) (b : I → K) {i k : I}
    (hk : k ∈ H) (hki : k ≠ i) (hb : b k = 0) :
    cofactor H b i = 0 := by
  unfold cofactor
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki,hk⟩) hb

/-- Two vanishing branches force a zero additive-pencil derivative. -/
theorem derivative_zero_of_two {I K : Type*} [DecidableEq I] [CommSemiring K]
    (H : Finset I) (b : I → K) {i k : I}
    (hi : i ∈ H) (hk : k ∈ H) (hne : i ≠ k)
    (hbi : b i = 0) (hbk : b k = 0) :
    ∑ j ∈ H, cofactor H b j = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i = j
  · subst j
    exact vanish_other_cofactor H b hk hne.symm hbk
  · exact vanish_other_cofactor H b hi h hbi

/-- The cofactor trace with one inserted coordinate is that coordinate times
the unweighted derivative, whenever the branch at that coordinate vanishes. -/
theorem weighted_trace_coordinate {I K : Type*} [DecidableEq I] [CommSemiring K]
    (H : Finset I) (b x : I → K) {k : I} (hk : k ∈ H) (hb : b k = 0) :
    (∑ j ∈ H, x j * cofactor H b j) =
      x k * (∑ j ∈ H, cofactor H b j) := by
  rw [Finset.sum_eq_single k, Finset.sum_eq_single k]
  · intro j _ h
    exact vanish_other_cofactor H b hk h.symm hb
  · exact fun h => (h hk).elim
  · intro j _ h
    rw [vanish_other_cofactor H b hk h.symm hb, mul_zero]
  · exact fun h => (h hk).elim

/-- Identity behind cyclic chirp multipoint evaluation. -/
theorem chirp_identity {R : Type*} [CommRing R] (a b : R) :
    2*a*b = a^2+b^2-(a-b)^2 := by ring


/-- Clearing the denominators of a Cauchy sum and evaluating at one of its
poles retains exactly the omitted-pole term. -/
theorem cauchy_pole {I K : Type*} [DecidableEq I] [CommRing K]
    (H : Finset I) (a b : I → K) {i : I} (hi : i ∈ H) :
    (∑ j ∈ H, a j * cofactor H (fun k => b k - b i) j) =
      a i * cofactor H (fun k => b k - b i) i := by
  apply Finset.sum_eq_single i
  · intro j _ hne
    rw [vanish_other_cofactor H (fun k => b k - b i) hi hne.symm (sub_self _),
      mul_zero]
  · exact fun h => (h hi).elim


/-- The two active sites with alternate angular bits have zero self word
at every shift in characteristic two. -/
theorem alternate_self_word {R : Type*} [CommRing R] (k : R) (h : (2 : R) = 0) :
    k+(k+1)+(-k)+(1-k)=0 := by
  calc
    _ = 2 := by ring
    _ = 0 := h

end Yamamura.Research.SepticCompactRow
