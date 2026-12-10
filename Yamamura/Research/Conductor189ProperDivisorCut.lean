import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace Yamamura.Research.Conductor189ProperDivisorCut

/-- A certificate placing the gcd inside a power of the small-prime
    reservoir rules out simultaneous large-prime support. -/
theorem excludes_common_prime {p a b d k : ℕ} (hp : p.Prime)
    (hd : ¬ p ∣ d) (ha : p ∣ a) (hcap : Nat.gcd a b ∣ d ^ k) :
    ¬ p ∣ b := by
  intro hb
  exact hd (hp.dvd_of_dvd_pow (dvd_trans (Nat.dvd_gcd ha hb) hcap))

/-- A common smooth cutoff in a product of conductor norms excludes
    even a single factor in that product. -/
theorem excludes_factor {p a b d k c : ℕ} (hp : p.Prime)
    (hd : ¬ p ∣ d) (ha : p ∣ a) (hc : c ∣ b)
    (hcap : Nat.gcd a b ∣ d ^ k) : ¬ p ∣ c := by
  intro hx
  exact excludes_common_prime hp hd ha hcap (dvd_trans hx hc)

/-- Dropping a smoothing prefactor coprime to p does not affect the
    prime support of an integral norm. -/
theorem scaled_support {p scale a : ℕ} (hp : p.Prime) (hs : ¬ p ∣ scale) :
    p ∣ scale * a ↔ p ∣ a := by
  constructor
  · intro h
    rcases hp.dvd_mul.mp h with hl | hr
    · exact (hs hl).elim
    · exact hr
  · intro h
    exact dvd_mul_of_dvd_right h scale

/-- Individual monomials agree after folding exponents by a root order. -/
theorem fold_power {S : Type*} [Monoid S] {z : S} {d : ℕ}
    (h : z ^ d = 1) (k r : ℕ) : z ^ (d*k+r) = z ^ r := by
  rw [pow_add, pow_mul, h, one_pow, one_mul]

/-- The determinant of multiplication by a+bX+cX² on 1,X,X²
    in the radical algebra X³=w. -/
theorem cubic_multiplication_determinant {S : Type*} [CommRing S]
    (a b c w : S) :
    a * (a*a - (w*c)*b) - (w*c) * (b*a - (w*c)*c) +
      (w*b) * (b*b - a*c) =
      a^3 + w*b^3 + w^2*c^3 - 3*w*a*b*c := by
  ring

/-- Integer pseudo-remainder for the two-label cubic cut. -/
theorem cubic_quadratic_prem {S : Type*} [CommRing S]
    (a b c x : S) :
    c^2 * (x^3 - 21*x - 28) - (c*x - b) * (c*x^2 + b*x + a) =
      (b^2 - a*c - 21*c^2)*x + (a*b - 28*c^2) := by
  ring

/-- Two distinct common roots force both quadratic coefficients of
    the pseudo-remainder to vanish. -/
theorem two_roots_kill_quadratic_cut {K : Type*} [Field K]
    {a b c s t : K} (hne : s ≠ t)
    (hms : s^3 - 21*s - 28 = 0) (hmt : t^3 - 21*t - 28 = 0)
    (hys : c*s^2 + b*s + a = 0) (hyt : c*t^2 + b*t + a = 0) :
    b^2 - a*c - 21*c^2 = 0 ∧ a*b - 28*c^2 = 0 := by
  have hs := (cubic_quadratic_prem a b c s).symm
  have ht := (cubic_quadratic_prem a b c t).symm
  rw [hms, hys, mul_zero, mul_zero, sub_zero] at hs
  rw [hmt, hyt, mul_zero, mul_zero, sub_zero] at ht
  have hdiff : (b^2 - a*c - 21*c^2) * (s-t) = 0 := by
    calc
      _ = ((b^2 - a*c - 21*c^2)*s+(a*b-28*c^2)) -
          ((b^2 - a*c - 21*c^2)*t+(a*b-28*c^2)) := by ring
      _ = 0 := by rw [hs, ht, sub_self]
  rcases mul_eq_zero.mp hdiff with hl | hh
  · exact ⟨hl, by simpa only [hl, zero_mul, zero_add] using hs⟩
  · exact (hne (sub_eq_zero.mp hh)).elim

end Yamamura.Research.Conductor189ProperDivisorCut
