import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

namespace Yamamura.Research.RelativeUnitSplitFibre

open scoped BigOperators

/-- The incidence expansion combining the diagonal and off-diagonal
character correlations. The integer Q is the finite-field cardinality
in the application. -/
theorem character_second_moment {H F : Type*} [DecidableEq H] [Fintype F]
    (s : Finset H) (c : H → F → ℤ) (Q : ℤ)
    (diag : ∀ h ∈ s, (∑ t : F, c h t * c h t) = Q - 1)
    (off : ∀ h ∈ s, ∀ k ∈ s, h ≠ k → (∑ t : F, c h t * c k t) = -1) :
    (∑ t : F, (∑ h ∈ s, c h t)^2) = (s.card : ℤ) * (Q - s.card) := by
  calc
    _ = ∑ h ∈ s, ∑ k ∈ s, ∑ t : F, c h t * c k t := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ = ∑ h ∈ s, (Q - (s.card : ℤ)) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [← Finset.sum_erase_add _ _ hh, diag h hh]
      have he : (∑ k ∈ s.erase h, ∑ t : F, c h t * c k t) =
          -(↑(s.erase h).card : ℤ) := by
        calc
          _ = ∑ _k ∈ s.erase h, (-1 : ℤ) := by
            apply Finset.sum_congr rfl
            intro k hk
            exact off h hh k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
          _ = _ := by simp
      rw [he]
      have hhcard : (s.erase h).card + 1 = s.card := Finset.card_erase_add_one hh
      have hc : ((s.erase h).card : ℤ) + 1 = (s.card : ℤ) := by exact_mod_cast hhcard
      omega
    _ = (s.card : ℤ) * (Q - s.card) := by simp [mul_sub]

/-- At Q=k q^2+1, the variance bound allows at most k−1
exceptional cosets before passing to inversion and Frobenius orbits. -/
theorem bad_coset_bound (q k b : ℕ) (hq : 1 < q)
    (hm : b * q^2 + 2*q ≤ k * q^2 + 1) : b < k := by
  by_contra! hb
  have h := Nat.mul_le_mul_right (q^2) hb
  omega

/-- Inversion and odd Frobenius orbits consume 2f cosets per invisible
real parent. For k≤2f there are no invisible parents. -/
theorem no_bad_real_parent (k f B : ℕ) (hk : k ≤ 2*f)
    (h : 2*f*B < k) : B = 0 := by
  by_contra! hB
  have hb := Nat.mul_le_mul_left (2*f) (show 1 ≤ B by omega)
  omega

/-- Permuting the child factors makes the quotient unit have norm one. -/
theorem relative_unit_permutation_norm {S U : Type*} [Fintype S] [CommGroup U]
    (e : Equiv.Perm S) (g : S → U) :
    (∏ i : S, g (e i) / g i) = 1 := by
  rw [Finset.prod_div_distrib, Equiv.prod_comp e g, div_self']

/-- If relative unit signs multiply to one along a fibre, constant
valuation parity on that fibre cannot contribute a negative sign. -/
theorem trivial_on_uniform_parity {S : Type*} (s : Finset S)
    (χ : S → ℤ) (m : ℕ) (hχ : (∏ i ∈ s, χ i) = 1) :
    (∏ i ∈ s, χ i ^ m) = 1 := by
  rw [Finset.prod_pow, hχ, one_pow]

/-- The square-chirp convolution exponent identity on odd torsion. -/
theorem chirp_exponents (i j : ℤ) :
    i^2 + j^2 - (i-j)^2 = 2*i*j := by ring

theorem chirp_step (i : ℤ) : (i+1)^2 - i^2 = 2*i+1 := by ring

end Yamamura.Research.RelativeUnitSplitFibre
