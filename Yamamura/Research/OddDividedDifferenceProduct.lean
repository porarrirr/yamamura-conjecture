module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.OddDividedDifferenceProduct

/-- A difference across opposite parity classes is odd. -/
public theorem odd_sub_of_even_odd_int {a b : ℤ} (ha : Even a) (hb : Odd b) :
    Odd (a - b) :=
  ha.sub_odd hb

/-- A difference across opposite parity classes is odd in the opposite order as well. -/
public theorem odd_sub_of_odd_even_int {a b : ℤ} (ha : Odd a) (hb : Even b) :
    Odd (a - b) := by
  rcases ha with ⟨u, hu⟩
  rcases hb with ⟨v, hv⟩
  use u - v
  rw [hu, hv]
  ring

/-- A finite product of odd integer factors is odd.  This is the parity input for the
integral divided-difference product once the mod-2 reductions are separated. -/
public theorem odd_finset_prod_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (h : ∀ i ∈ s, Odd (f i)) :
    Odd (∏ i ∈ s, f i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro h
    simp
  · intro a s has ih h
    rw [Finset.prod_insert has]
    exact Odd.mul (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end Yamamura.Research.OddDividedDifferenceProduct
