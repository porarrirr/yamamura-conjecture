module

public import Yamamura.Research.OddSquareGalois
public import Yamamura.Research.TruncatedLogConductorProduct
public import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring

/-! Two marked values retain the leading units even when the two depths
are both odd. Only the two separate congruences have to be computed. -/
@[expose] public section
namespace Yamamura.Research.MarkedContact

open TruncatedLogConductorProduct ClearedTruncatedLog Polynomial

/-- The marks are the actual cleared norms. -/
noncomputable def layer (n d : ℕ) : ℤ :=
  (cyclotomic d ℤ).resultant (integralPoly n (denominator n))

theorem two_layers {q : ℕ} (hq : q.Prime) :
    conductorProduct (q^2) = layer (q^2) q * layer (q^2) (q^2) := by
  have h : (q^2).divisors.erase 1 = {q, q^2} := by
    ext d
    rw [Finset.mem_erase, Nat.mem_divisors_prime_pow hq]
    have h1 := hq.ne_one
    have h2 : q^2 ≠ 1 := by
      have := Nat.pow_right_injective hq.two_le
      exact fun e => (by decide : (2:ℕ) ≠ 0) (this (e.trans (pow_zero q).symm))
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, i, hi, rfl⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp_all
    · rintro (hd | hd) <;> subst d
      · exact ⟨h1, 1, by decide, (pow_one q).symm⟩
      · exact ⟨h2, 2, by decide, rfl⟩
  have hne : q ≠ q^2 := fun e => (by decide : (1:ℕ) ≠ 2)
    (Nat.pow_right_injective hq.two_le ((pow_one q).trans e))
  unfold conductorProduct
  rw [h, Finset.prod_pair hne]
  rfl

/-- A congruence at precision d*m both certifies the divisor and
determines the reduction of the quotient, without computing it. -/
theorem unpack {R d u : ℤ} {m : ℕ} (h : d * (m : ℤ) ∣ R - d*u) :
    ∃ r : ℤ, R = d*r ∧ (r : ZMod m) = u := by
  obtain ⟨k, hk⟩ := h
  refine ⟨u + m*k, ?_, ?_⟩
  · rw [mul_add, ← mul_assoc, ← hk, add_sub_cancel]
  · simp

/-- Distinct precisions are allowed. In particular d = p^i, e = p^j
can remove two odd depths, even of different sizes. -/
theorem marked_obstruction {R S d e u v : ℤ} {m : ℕ}
    (hne : d * e ≠ 0) (he : IsSquare (d * e))
    (hr : d * (m : ℤ) ∣ R - d*u) (hs : e * (m : ℤ) ∣ S - e*v)
    (hunit : ¬ IsSquare ((u : ZMod m) * v)) :
    ¬ IsSquare (R*S) := by
  obtain ⟨r, rfl, hu⟩ := unpack hr
  obtain ⟨s, rfl, hv⟩ := unpack hs
  intro h
  have h' : IsSquare ((r*s)*(d*e)) := by
    rw [show r*s*(d*e) = d*r*(e*s) by ring]
    exact h
  have hsq := (IsSquare.of_mul_right hne h' he).map (Int.castRingHom (ZMod m))
  apply hunit
  simpa only [map_mul, Int.coe_castRingHom, hu, hv] using hsq

/-- An arbitrary cut of the actual conductor product is allowed. -/
theorem symmetric_of_marks {k m : ℕ} (hk : 3 ≤ k) (ho : Odd k)
    {R S d e u v : ℤ} (cut : conductorProduct (k^2) = R*S)
    (hne : d * e ≠ 0) (he : IsSquare (d * e))
    (hr : d * (m : ℤ) ∣ R - d*u) (hs : e * (m : ℤ) ∣ S - e*v)
    (hunit : ¬ IsSquare ((u : ZMod m) * v)) :
    Nonempty ((truncatedLog (k^2)).Gal ≃* Equiv.Perm (Fin (k^2))) := by
  apply (OddSquare.galois_iff hk).mpr
  intro hdisc
  have h := Rat.isSquare_intCast_iff.mp
    (conductorProduct_isSquare_of_discr_isSquare (pow_two k) ho hdisc)
  rw [cut] at h
  exact marked_obstruction hne he hr hs hunit h

theorem prime_symmetric_of_marks {q m : ℕ} (hq : q.Prime) (ho : Odd q)
    {d e u v : ℤ} (hne : d * e ≠ 0) (he : IsSquare (d * e))
    (hr : d * (m : ℤ) ∣ layer (q^2) q - d*u)
    (hs : e * (m : ℤ) ∣ layer (q^2) (q^2) - e*v)
    (hunit : ¬ IsSquare ((u : ZMod m) * v)) :
    Nonempty ((truncatedLog (q^2)).Gal ≃* Equiv.Perm (Fin (q^2))) := by
  have h2 := hq.two_le
  have h3 := Nat.odd_iff.mp ho
  exact symmetric_of_marks (by omega) ho (two_layers hq) hne he hr hs hunit

end Yamamura.Research.MarkedContact
