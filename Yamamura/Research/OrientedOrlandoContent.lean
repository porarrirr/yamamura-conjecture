import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace Yamamura.Research.OrientedOrlandoContent

open scoped BigOperators

theorem dyadic_cubic {R : Type*} [CommRing R] (t : R)
    (h : (2 : R)=0) : (t+1)^3+1 = t^3+t^2+t := by
  calc
    _ = t^3+t^2+t+2*(t^2+t+1) := by ring
    _ = _ := by rw [h, zero_mul, add_zero]

theorem pair_wedge {R : Type*} [CommRing R] (a b c d : R) :
    (a+b)*(d-c)+(c+d)*(b-a) = 2*(b*d-a*c) := by ring

theorem dyadic_budget_double (n k : ℤ) :
    n*(n-1)+2*k*(k-1)-2*k*(n-1) =
    k*(k-1)+(n-k)*(n-k-1) := by ring

theorem min_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (c : ℕ) :
    min (∑ i ∈ s, f i) c ≤ ∑ i ∈ s, min (f i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    omega

theorem cross_min_budget {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ℕ) (g : κ → ℕ) :
    min (∑ i ∈ s,f i) (∑ j ∈ t,g j) ≤
      ∑ i ∈ s, ∑ j ∈ t,min (f i) (g j) := by
  calc
    _ ≤ ∑ i ∈ s,min (f i) (∑ j ∈ t,g j) := min_sum_le s f _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      simpa only [min_comm] using min_sum_le t g (f i))

theorem synchronized_pair {R : Type*} [CommRing R]
    (a b c d delta q : R) (h : q*delta^2 = -1) :
    (a+b*delta)*(c+d*delta)+(a-b*delta)*(c-d*delta)
      = 2*(q*a*c-b*d)*(-delta^2) := by
  calc
    _ = 2*a*c+2*b*d*delta^2 := by ring
    _ = 2*a*c*(- (q*delta^2))+2*b*d*delta^2 := by rw [h]; ring
    _ = _ := by ring

theorem mobius_pair {R : Type*} [CommRing R] (q t x y : R) :
    x+t-(q*t*x-1)*y = x+y-t*(q*x*y-1) := by ring

end Yamamura.Research.OrientedOrlandoContent
