import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log

namespace Yamamura.Research.TransportActualCancellationProfile

/-- Exponent transport is an exact identity on the old torsion,
independent of the new prime q and its residue-field degree. -/
theorem power_transport {K : Type*} [Monoid K] {x : K} {m a b : ℕ}
    (hm : x^m=1) (h : a%m=b%m) : x^a=x^b := by
  have red (j : ℕ) : x^j=x^(j%m) := by
    calc
      x^j=x^(j%m+m*(j/m)) := by rw [Nat.mod_add_div]
      _=x^(j%m) := by rw [pow_add,pow_mul,hm,one_pow,mul_one]
  rw [red a,red b,h]

open scoped BigOperators in
/-- Equality of the old normalized short Horner evaluations when
the surviving coefficient list is unchanged. -/
theorem old_evaluation_transport {K : Type*} [CommSemiring K]
    {x : K} {m a b : ℕ} (hm : x^m=1) (h : a%m=b%m)
    (t : ℕ) (c : ℕ → K) :
    (∑ j ∈ Finset.range t, c j*x^(a*j)) =
     ∑ j ∈ Finset.range t, c j*x^(b*j) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_mul,pow_mul,power_transport hm h]

private def q : ℕ := 1115084881
private def n : ℕ := 25*q^2

theorem exact_fixture_arithmetic :
    n=31085357295869604025 ∧ q%7440=1 ∧ q%902=9 ∧
    (6*2^n.log2<4*n ∧ 4*n<7*2^n.log2) ∧
    Nat.powMod 2 25 83=22 ∧
    Nat.powMod 2 25 23=8 := by decide

theorem independent_rank_rows :
    ((1:ZMod 2)*1-0*1=1) ∧ ((0:ZMod 2)+1+0=1) := by decide

end Yamamura.Research.TransportActualCancellationProfile
