module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Removing simultaneous contacts and descending a surviving squareclass

The linear map takes the conductor masks to the words at the selected primes.
For a cyclic group of order N a power of two, use R = F₂[t]/(t^N),
t = 1 + g and the constant term for π. The descent theorems concern the
field action. The arithmetic and prime distribution inputs are separate.
-/

public section
namespace Yamamura.Research.OddContactForests

section Lift

variable {R k : Type*} [CommRing R] [CommRing k] {ι κ : Type*}
    (π : R →+* k) (t : R) (A : (ι → R) →ₗ[R] (κ → R))

private theorem factor_vector (ker : ∀ r, π r = 0 → t ∣ r)
    (v : κ → R) (hv : ∀ i, π (v i) = 0) : ∃ w : κ → R, v = t • w := by
  choose w hw using fun i => ker (v i) (hv i)
  exact ⟨w, funext hw⟩

/-- Surjectivity of the residue system suffices, without assuming an
invertible submatrix has already been lifted. -/
theorem solve_rows (ker : ∀ r, π r = 0 → t ∣ r)
    {N : ℕ} (hn : t ^ N = 0)
    (hs : ∀ y : κ → k, ∃ x, π ∘ A x = y) :
    Function.Surjective A := by
  have step (n : ℕ) (v : κ → R) : ∃ x w, v = A x + t ^ n • w := by
    induction n with
    | zero => exact ⟨0, v, by simp⟩
    | succ n ih =>
      obtain ⟨x, w, hx⟩ := ih
      obtain ⟨b, hb⟩ := hs (π ∘ w)
      obtain ⟨z, hz⟩ := factor_vector π t ker (w - A b) (by
        intro i
        rw [Pi.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun hb i).symm)
      refine ⟨x + t ^ n • b, z, ?_⟩
      rw [hx, map_add, map_smul, pow_succ, mul_smul, ← hz, smul_sub]
      abel
  intro v
  obtain ⟨x, w, hx⟩ := step N v
  exact ⟨x, by simpa [hn] using hx.symm⟩

/-- Keep every prescribed binary augmentation, including the all-ones
vector used for a block, and erase all the selected rows at once. -/
theorem lift_kernel (ker : ∀ r, π r = 0 → t ∣ r)
    (ht : π t = 0) {N : ℕ} (hn : t ^ N = 0)
    (hs : ∀ y : κ → k, ∃ x, π ∘ A x = y)
    (b : ι → R) (hb : ∀ i, π (A b i) = 0) :
    ∃ c, π ∘ c = π ∘ b ∧ A c = 0 := by
  obtain ⟨w, hw⟩ := factor_vector π t ker (A b) hb
  obtain ⟨x, rfl⟩ := solve_rows π t A ker hn hs w
  refine ⟨b - t • x, ?_, ?_⟩
  · funext i
    simp [Pi.smul_apply, ht]
  · rw [map_sub, map_smul, hw, sub_self]

end Lift

section Descent

variable {E : Type} [Field E] [Algebra ℚ E] (g : E ≃ₐ[ℚ] E)

/-- Applying 1+g a power-of-two number of times leaves only the two
end terms up to a square factor. -/
theorem iterate_pair (k : ℕ) (x : E) :
    ∃ u : E, (fun z => z * g z)^[2 ^ k] x = x * (g ^ (2 ^ k)) x * u ^ 2 := by
  induction k generalizing x with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    let f := fun z => z * g z
    obtain ⟨u, hu⟩ := ih x
    obtain ⟨v, hv⟩ := ih (f^[2 ^ k] x)
    refine ⟨(g ^ (2 ^ k)) x * u * (g ^ (2 ^ k)) u * v, ?_⟩
    change f^[2 ^ k] x = _ at hu
    rw [pow_succ, mul_two, Function.iterate_add_apply, hv, hu, pow_add,
      AlgEquiv.mul_apply, map_mul, map_mul, map_pow]
    ring

omit [Algebra ℚ E] in
private theorem last_step {f : E → E} (n : ℕ) (x : E)
    (hx : ¬ IsSquare x) (he : IsSquare (f^[n] x)) :
    ∃ j < n, ¬ IsSquare (f^[j] x) ∧ IsSquare (f (f^[j] x)) := by
  induction n with
  | zero => exact (hx he).elim
  | succ n ih =>
    by_cases h : IsSquare (f^[n] x)
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hj'⟩
    · exact ⟨n, Nat.lt_succ_self _, h, by rwa [Function.iterate_succ_apply'] at he⟩

variable [FiniteDimensional ℚ E] [IsGalois ℚ E] [IsCyclic (E ≃ₐ[ℚ] E)]

/-- Extract a nontrivial rational class from a nonsquare in a cyclic
2-extension with no element of norm -1. Only iterated adjacent products
are used, so places where all conjugate valuations are even stay even.
The invariant-class step uses Hilbert 90 as in PR 910. -/
theorem rational_companion (hgen : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hnorm : ∀ x : E, Algebra.norm ℚ x ≠ -1)
    {k : ℕ} (hord : g ^ (2 ^ k) = 1) {z : E} (hz : ¬ IsSquare z) :
    ∃ j < 2 ^ k, ∃ d : ℚ, ¬ IsSquare (algebraMap ℚ E d) ∧
      ∃ b : E, (fun x => x * g x)^[j] z = algebraMap ℚ E d * b ^ 2 ∧
        ¬ IsSquare ((fun x => x * g x)^[j] z) := by
  let f := fun x => x * g x
  obtain ⟨u, hu⟩ := iterate_pair g k z
  have he : IsSquare (f^[2 ^ k] z) := by
    refine ⟨z * u, ?_⟩
    rw [show f^[2 ^ k] z = _ from hu, hord, AlgEquiv.one_apply]
    ring
  obtain ⟨j, hj, hy, hy'⟩ := last_step (f := f) _ z hz he
  let y := f^[j] z
  have h0 : y ≠ 0 := fun h => hy ⟨0, h.trans (mul_zero _).symm⟩
  obtain ⟨a, ha⟩ := hy'
  change y * g y = a * a at ha
  have hc : g y = (a / y) ^ 2 * y := by
    rw [div_pow, sq a, ← ha]
    field_simp
  have h1 : Algebra.norm ℚ (a / y) ^ 2 = 1 := by
    apply mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr h0 : Algebra.norm ℚ y ≠ 0)
    rw [one_mul, ← map_pow, ← map_mul, ← hc, Algebra.norm_eq_of_algEquiv]
  obtain ⟨v, hv⟩ := groupCohomology.exists_div_of_norm_eq_one hgen
    ((sq_eq_one_iff.mp h1).resolve_right (hnorm _))
  have hvg : (v : E) = a / y * g (v : E) :=
    (div_eq_iff ((map_ne_zero_iff g g.injective).mpr v.ne_zero)).mp hv
  have hfix : g ((v : E) ^ 2 * y) = (v : E) ^ 2 * y := by
    rw [map_mul, map_pow, hc, ← mul_assoc, mul_comm (g (v : E) ^ 2), ← mul_pow, ← hvg]
  have hm : g ∈ MulAction.stabilizer (E ≃ₐ[ℚ] E) ((v : E) ^ 2 * y) :=
    MulAction.mem_stabilizer_iff.mpr hfix
  obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((v : E) ^ 2 * y)).mpr fun σ =>
      MulAction.mem_stabilizer_iff.mp (Subgroup.zpowers_le_of_mem hm (hgen σ))
  have hrep : y = algebraMap ℚ E d * (v : E)⁻¹ ^ 2 := by
    rw [hd, mul_right_comm, ← mul_pow, mul_inv_cancel₀ v.ne_zero, one_pow, one_mul]
  refine ⟨j, hj, d, ?_, (v : E)⁻¹, hrep, hy⟩
  rintro ⟨w, hw⟩
  apply hy
  refine ⟨w * (v : E)⁻¹, ?_⟩
  change y = _
  rw [hrep, hw]
  ring

/-- Lift the linear constraints and descend without reintroducing the
erased rows. Here ρ is the vector of local parity words at the selected
primes. No assertion about the size of the resulting rational class is
required. -/
theorem erase_and_descend (hgen : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hnorm : ∀ x : E, Algebra.norm ℚ x ≠ -1)
    {a : ℕ} (hord : g ^ (2 ^ a) = 1)
    {R k : Type*} [CommRing R] [CommRing k] {ι κ : Type*}
    (π : R →+* k) (t : R) (A : (ι → R) →ₗ[R] (κ → R))
    (ker : ∀ r, π r = 0 → t ∣ r)
    (ht : π t = 0) (hn : t ^ (2 ^ a) = 0)
    (hs : ∀ y : κ → k, ∃ x, π ∘ A x = y)
    (b : ι → R) (hb : ∀ i, π (A b i) = 0)
    (z : (ι → R) → E) (ρ : E → κ → R)
    (hz : ∀ c, π ∘ c = π ∘ b → ¬ IsSquare (z c))
    (hrow : ∀ c, ρ (z c) = A c)
    (hshift : ∀ x, ρ (x * g x) = t • ρ x)
    (hsq : ∀ x y, y ≠ 0 → ρ (x * y ^ 2) = ρ x) :
    ∃ c, π ∘ c = π ∘ b ∧ A c = 0 ∧
      ∃ j < 2 ^ a, ∃ d : ℚ, ¬ IsSquare (algebraMap ℚ E d) ∧
        ρ (algebraMap ℚ E d) = 0 ∧
        ∃ v : E, (fun x => x * g x)^[j] (z c) = algebraMap ℚ E d * v ^ 2 ∧
          ¬ IsSquare ((fun x => x * g x)^[j] (z c)) := by
  obtain ⟨c, hc, hc0⟩ := lift_kernel π t A ker ht hn hs b hb
  obtain ⟨j, hj, d, hd, v, hrep, hv⟩ := rational_companion g hgen hnorm hord (hz c hc)
  have hvan (i : ℕ) : ρ ((fun x => x * g x)^[i] (z c)) = 0 := by
    induction i with
    | zero => exact (hrow c).trans hc0
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (hshift _).trans (by rw [ih, smul_zero])
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv ⟨0, by simpa using hrep⟩
  have h := hvan j
  rw [hrep, hsq _ _ hv0] at h
  exact ⟨c, hc, hc0, j, hj, d, hd, h, v, hrep, hv⟩

end Descent

end Yamamura.Research.OddContactForests
