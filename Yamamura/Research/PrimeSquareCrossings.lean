module

public import Yamamura.Research.TruncatedLogConductorProduct
public import Yamamura.Research.OddSquareGalois
import Yamamura.Research.ActualBinaryResultant
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-! # Crossing between prime conductors and conductors divisible by a square

The exponents below are finite comparisons in logarithmic coordinates.
The parity transfer uses the actual cleared polynomial and permits arbitrary
nonnegative weights on the primes. -/

@[expose] public noncomputable section
namespace Yamamura.Research.PrimeSquareCrossings

open Polynomial ClearedTruncatedLog TruncatedLogConductorProduct

/-- For a common prime at e and a multiple of e², interpolate the residue,
height and harmonic bounds. a = log_m e, j = log_m J, u = log_m U.
The slack c accounts for constants, rounding and logarithms. -/
theorem same_bound {a j u z c : ℚ}
    (hres : z ≤ 2 - 2*a + u - j + c)
    (hheight : z ≤ a + 2*j - u + c)
    (horbit : 4*u ≤ 2*a + j + c) :
    10*z ≤ 14 - 9*a + 11*c := by
  linarith only [hres, hheight, horbit]

/-- For distinct primes e and t, bound the smaller of the t² projection
and the full CRT count. The two terms of the latter have different costs. -/
theorem different_bound {a j u v z c : ℚ}
    (hres : z ≤ 2*a - j + v + c)
    (hcrt : z ≤ max (u + v) (a + u + v - j) + c)
    (horbit : 4*u ≤ 2*a + j + c)
    (hv : v ≤ 1-a) (hvj : v ≤ j + c) (hc : 0 ≤ c) :
    5*z ≤ max (7*a + 1) (5-a) + 10*c := by
  rcases le_total (u + v) (a + u + v - j) with h|h
  · rw [max_eq_right h] at hcrt
    have hlo := le_max_left (7*a + 1) (5-a)
    linarith
  · rw [max_eq_left h] at hcrt
    have hlo := le_max_right (7*a + 1) (5-a)
    linarith

/-- Count distinct prime divisors even when several primes use the same
short harmonic resultant. Each such prime must pay its whole orbit length. -/
theorem height_count {P D : Finset ℕ} {U : ℕ} {R H : ℕ → ℕ}
    (hp : ∀ x ∈ P, Nat.Prime x)
    (hpay : ∀ x ∈ P, ∃ j ∈ D, x ^ U ∣ R j)
    (hpos : ∀ j ∈ D, R j ≠ 0)
    (hsize : ∀ j ∈ D, R j ≤ 2 ^ H j) :
    U * P.card ≤ ∑ j ∈ D, H j := by
  let A := ∏ x ∈ P, x ^ U
  let B := ∏ j ∈ D, R j
  have hp0 : ∀ x ∈ P, x ^ U ≠ 0 := fun x hx => pow_ne_zero _ (hp x hx).ne_zero
  have ha : A ≠ 0 := Finset.prod_ne_zero_iff.mpr hp0
  have hb : B ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have hdvd : A ∣ B := by
    apply (Nat.factorization_le_iff_dvd ha hb).mp
    intro p
    change (∏ x ∈ P, x ^ U).factorization p ≤ _
    rw [Nat.factorization_prod_apply hp0]
    by_cases h : p ∈ P
    · obtain ⟨j, hj, hjd⟩ := hpay p h
      have hdiv : p ^ U ∣ B := hjd.trans (Finset.dvd_prod_of_mem R hj)
      rw [Finset.sum_eq_single_of_mem p h]
      · exact (Nat.factorization_le_iff_dvd (hp0 p h) hb).mpr hdiv p
      intro x hx hne
      rw [Nat.factorization_pow, Finsupp.smul_apply, (hp x hx).factorization,
        Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero]
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      intro x hx
      have hne : p ≠ x := fun he => h (he.symm ▸ hx)
      rw [Nat.factorization_pow, Finsupp.smul_apply, (hp x hx).factorization,
        Finsupp.single_eq_of_ne hne, smul_zero]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (U * P.card) = ∏ _x ∈ P, 2 ^ U := by rw [pow_mul, Finset.prod_const]
    _ ≤ A := Finset.prod_le_prod fun x hx => Nat.pow_le_pow_left (hp x hx).two_le _
    _ ≤ B := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdvd
    _ ≤ ∏ j ∈ D, 2 ^ H j := Finset.prod_le_prod hsize
    _ = _ := (Finset.prod_pow_eq_pow_sum D H 2)

def mass (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∏ d ∈ S, ((cyclotomic d ℤ).resultant (integralPoly n (denominator n))).natAbs

def indices (n : ℕ) : Finset ℕ := n.divisors.erase 1

private theorem mass_ne {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (h : S ⊆ indices n) :
    mass n S ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro d hd
  obtain ⟨hne, hdv⟩ := Finset.mem_erase.mp (h hd)
  have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdv).1 (by omega)
  exact Int.natAbs_ne_zero.mpr (nonzero_actual_resultant n d hn (by omega))

/-- Removing two disjoint groups of conductors. A mismatch forces an
odd valuation in the *remaining product* when the discriminant is square. -/
theorem transfer {m p : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    {S T : Finset ℕ} (hs : S ⊆ indices (m^2)) (ht : T ⊆ indices (m^2) \ S)
    (hd : IsSquare (truncatedLog (m^2)).discr)
    (ha : Odd ((mass (m^2) S).factorization p))
    (hb : ¬ Odd ((mass (m^2) T).factorization p)) :
    Odd ((mass (m^2) ((indices (m^2) \ S) \ T)).factorization p) := by
  have hn : 2 ≤ m^2 := by nlinarith
  have h₁ : indices (m^2) \ S ⊆ indices (m^2) := Finset.sdiff_subset
  have heq : (conductorProduct (m^2)).natAbs = mass (m^2) (indices (m^2)) := by
    unfold conductorProduct
    change Int.natAbsHom _ = _
    rw [map_prod]
    rfl
  have hnot : ¬ Odd ((conductorProduct (m^2)).natAbs.factorization p) :=
    fun h => discr_not_isSquare_of_odd_conductorProduct (pow_two m) ho h hd
  have split {U V : Finset ℕ} (h : V ⊆ U) :
      mass (m^2) U = mass (m^2) (U \ V) * mass (m^2) V :=
    (Finset.prod_sdiff h).symm
  have h₂ : (indices (m^2) \ S) \ T ⊆ indices (m^2) :=
    Finset.sdiff_subset.trans h₁
  rw [heq, split hs, Nat.factorization_mul (mass_ne hn h₁) (mass_ne hn hs),
    split ht, Nat.factorization_mul (mass_ne hn h₂) (mass_ne hn (ht.trans h₁)),
    Finsupp.add_apply, Finsupp.add_apply] at hnot
  simp only [Nat.odd_iff] at ha hb hnot ⊢
  omega

/-- T is the group of conductors that we intend to remove. A prime in P
with odd valuation on S must either be an exception (set E), survive
above m², or have odd valuation on the remaining conductors. -/
theorem forced_weight {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    {S T : Finset ℕ} (hs : S ⊆ indices (m^2)) (ht : T ⊆ indices (m^2) \ S)
    {P E : Finset ℕ} (w : ℕ → ℕ)
    (ha : ∀ p ∈ P, Odd ((mass (m^2) S).factorization p))
    (hex : ∀ p ∈ P, p ≤ m^2 → Odd ((mass (m^2) T).factorization p) → p ∈ E)
    (hd : IsSquare (truncatedLog (m^2)).discr) :
    ∑ p ∈ P, w p ≤ (∑ p ∈ E, w p) +
      ∑ p ∈ P.filter (fun p => m^2 < p ∨
        Odd ((mass (m^2) ((indices (m^2) \ S) \ T)).factorization p)), w p := by
  have hsub : P \ E ⊆ P.filter (fun p => m^2 < p ∨
      Odd ((mass (m^2) ((indices (m^2) \ S) \ T)).factorization p)) := by
    intro p hp
    obtain ⟨hpP, hpE⟩ := Finset.mem_sdiff.mp hp
    refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
    rcases lt_or_ge (m^2) p with h|h
    · exact Or.inl h
    exact Or.inr (transfer hm ho hs ht hd (ha p hpP) (fun hb => hpE (hex p hpP h hb)))
  have h1 := Finset.sum_le_sum_of_subset (f := w) hsub
  have h2 := Finset.sum_le_sum_of_subset (f := w) (Finset.inter_subset_right (s₁ := P) (s₂ := E))
  have h3 := Finset.sum_inter_add_sum_sdiff P E w
  omega

/-- Finite symmetric-group test, with all exceptional weights exposed. -/
theorem symmetric {m : ℕ} (hm : 3 ≤ m) (ho : Odd m)
    {S T : Finset ℕ} (hs : S ⊆ indices (m^2)) (ht : T ⊆ indices (m^2) \ S)
    {P E : Finset ℕ} (w : ℕ → ℕ)
    (ha : ∀ p ∈ P, Odd ((mass (m^2) S).factorization p))
    (hex : ∀ p ∈ P, p ≤ m^2 → Odd ((mass (m^2) T).factorization p) → p ∈ E)
    (hgap : (∑ p ∈ E, w p) +
      (∑ p ∈ P.filter (fun p => m^2 < p ∨
        Odd ((mass (m^2) ((indices (m^2) \ S) \ T)).factorization p)), w p)
      < ∑ p ∈ P, w p) :
    Nonempty ((truncatedLog (m^2)).Gal ≃* Equiv.Perm (Fin (m^2))) :=
  (OddSquare.galois_iff hm).mpr fun hd =>
    (Nat.not_le_of_gt hgap) (forced_weight hm ho hs ht w ha hex hd)

end Yamamura.Research.PrimeSquareCrossings
