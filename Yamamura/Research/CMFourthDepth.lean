module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Ring

/-! Algebraic and residue-field steps of the signed half-product obstruction.
The number-field and analytic inputs in the companion note are not asserted here. -/

@[expose] public section

namespace Yamamura.Research.FourthDepth

theorem even_frob {p f : ℕ} (hp : p % 4 = 3) (hf : Even f) :
    ∃ r : ℕ, p ^ f + 1 = 2 * (2 * r + 1) := by
  have he : p ^ f % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hf
    have hp2 : p ^ 2 % 4 = 1 := by
      rw [Nat.pow_mod, hp]
    rw [← two_mul, pow_mul, Nat.pow_mod, hp2, one_pow]
    decide
  exact ⟨p ^ f / 4, by omega⟩

theorem negative_norm {p f : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (hf : Even f)
    {K : Type*} [Field K] (φ : ZMod p →+* K) {u t : ZMod p} {b : K}
    (hy : b ^ 2 = -φ (u ^ 2)) (ht : φ t = b * b ^ (p ^ f)) :
    t = -(u ^ 2) := by
  apply φ.injective
  obtain ⟨r, hr⟩ := even_frob hp hf
  have hodd : Odd (2*r+1) := ⟨r, rfl⟩
  rw [ht, ← pow_succ', hr, pow_mul, hy, hodd.neg_pow, ← map_pow, ← pow_mul,
      ← hr, pow_succ, ZMod.pow_card_pow, map_neg, sq]

theorem norm_not_square {p f : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (hf : Even f)
    {K : Type*} [Field K] (φ : ZMod p →+* K) {u t : ZMod p} {b : K}
    (hu : u ≠ 0) (hy : b ^ 2 = -φ (u ^ 2)) (ht : φ t = b * b ^ (p ^ f)) :
    ¬IsSquare t := by
  rw [negative_norm hp hf φ hy ht, ← neg_one_mul]
  intro h
  have h' : IsSquare (-1 : ZMod p) :=
    IsSquare.of_mul_right (pow_ne_zero 2 hu) h ⟨u, sq u⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp h') hp

theorem no_even_inertia {f k u : ℕ} (hf : 4 ∣ f) (he : 2 * u = f * k) : Even u := by
  obtain ⟨r, hr⟩ := hf
  rw [hr, mul_assoc] at he
  exact ⟨r*k, by omega⟩

theorem no_quadratic_inertia {u k : ℕ} (hk : Even k) (he : 2 * u = 2 * k) : Even u := by
  have : u = k := by omega
  exact this.symm ▸ hk

theorem fourth_mismatch {ι : Type*} [Fintype ι] (a b : ι → ℕ)
    (he : Even (∑ i, a i)) (hu : ((∑ i, a i) + ∑ i, b i) % 4 = 2) :
    ∃ i, a i % 4 ≠ b i % 4 := by
  by_contra! hn
  have h : (∑ i, a i) ≡ (∑ i, b i) [MOD 4] :=
    by
      unfold Nat.ModEq
      rw [Finset.sum_nat_mod _ 4 a, Finset.sum_nat_mod _ 4 b]
      simp only [hn]
  obtain ⟨j, hj⟩ := he
  unfold Nat.ModEq at h
  omega

theorem add_self_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem high_row (m : ℕ) (u v : ℕ → ZMod 2)
    (hp : ∀ i, u (i + 2 * m) = u i)
    (hv : ∀ i, v i = u i + u (i+1) + u (i+m) + u (i+m+1)) :
    (∀ i, v (i+m) = v i) ∧ (∑ i ∈ Finset.range m, v i) = 0 := by
  let w (i : ℕ) := u i + u (i+m)
  have hw (i : ℕ) : w (i+m) = w i := by
    dsimp [w]
    rw [show i+m+m=i+2*m by omega, hp, add_comm]
  have hw' (i : ℕ) : v i = w i + w (i+1) := by
    dsimp [w]
    rw [hv, show i+1+m=i+m+1 by omega]
    ring
  constructor
  · intro i
    rw [hw', hw', hw, show i+m+1=i+1+m by omega, hw]
  · have ht (k : ℕ) : (∑ i ∈ Finset.range k, v i) = w 0 + w k := by
      induction k with
      | zero => rw [Finset.sum_range_zero, add_self_zero]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, hw', add_assoc, ← add_assoc (w k) (w k),
          add_self_zero, zero_add]
    have h0 : w m = w 0 := by simpa using hw 0
    rw [ht, h0, add_self_zero]

theorem half_rotation {E : Type*} [Field E] (m : ℕ) (g : E ≃+* E) (z : ℕ → E)
    (hz : ∀ i, g (z i) = z (i+1)) :
    g (∏ i ∈ Finset.range m, z i) * z 0 = (∏ i ∈ Finset.range m, z i) * z m := by
  rw [map_prod, ← Finset.prod_range_succ, Finset.prod_range_succ']
  simp only [hz]

theorem invariant_squareclass {E : Type*} [Field E] (g : E ≃+* E)
    {z w Y r : E} (hz : z ≠ 0) (hY : Y ≠ 0) (h : g Y * z = Y * w)
    (hr : r ^ 2 = z * w) : g Y / Y = (r / z) ^ 2 := by
  rw [div_pow, hr, div_eq_div_iff hY (pow_ne_zero _ hz)]
  calc
    _ = (g Y * z) * z := by ring
    _ = _ := by rw [h]; ring

theorem cm_invariant_descent {E : Type} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] [IsCyclic (E ≃ₐ[ℚ] E)]
    (g : E ≃ₐ[ℚ] E) (hgen : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hcm : ∀ x : E, 0 ≤ Algebra.norm ℚ x)
    {Y c : E} (hY : Y ≠ 0) (hc : g Y / Y = c ^ 2) :
    ∃ d : ℚ, ∃ b : E, Y = algebraMap ℚ E d * b ^ 2 := by
  have hgy : g Y = c ^ 2 * Y := (div_eq_iff hY).mp hc
  have hc2 : Algebra.norm ℚ c ^ 2 = 1 := by
    apply mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr hY :
      Algebra.norm ℚ Y ≠ 0)
    rw [one_mul, ← map_pow, ← map_mul, ← hgy, Algebra.norm_eq_of_algEquiv]
  have hc1 : Algebra.norm ℚ c = 1 := by
    rcases sq_eq_one_iff.mp hc2 with h | h
    · exact h
    · have h' := hcm c
      rw [h] at h'
      exact False.elim ((by decide : ¬(0:ℚ) ≤ -1) h')
  obtain ⟨v, hv⟩ := groupCohomology.exists_div_of_norm_eq_one hgen hc1
  have hv' : (v : E) = c * g (v : E) :=
    (div_eq_iff ((map_ne_zero_iff g g.injective).mpr v.ne_zero)).mp hv
  have hfix : g ((v:E)^2 * Y) = (v:E)^2 * Y := by
    rw [map_mul, map_pow, hgy]
    calc
      _ = (c * g (v:E)) ^ 2 * Y := by ring
      _ = _ := by rw [← hv']
  have hst : g ∈ MulAction.stabilizer (E ≃ₐ[ℚ] E) ((v:E)^2 * Y) :=
    MulAction.mem_stabilizer_iff.mpr hfix
  obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed
      (F := ℚ) ((v:E)^2 * Y)).mpr
    (fun σ => MulAction.mem_stabilizer_iff.mp (Subgroup.zpowers_le_of_mem hst (hgen σ)))
  refine ⟨d, (v:E)⁻¹, ?_⟩
  rw [hd, mul_right_comm, ← mul_pow, mul_inv_cancel₀ v.ne_zero, one_pow, one_mul]

theorem exclusive_odd_support (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    ((a+b) % 4 = 2 ↔ (a+3*b) % 4 ≠ 2) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  omega

theorem repeated_even_support (a b : ℕ) (hb : Even b) :
    ((a+b) % 4 = 2 ↔ (a+3*b) % 4 = 2) := by
  obtain ⟨y, hy⟩ := hb
  omega

end Yamamura.Research.FourthDepth
