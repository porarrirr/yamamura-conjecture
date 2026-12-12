module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.NoncircularProbeRank

/-- At a split prime the two harmonic rows and two unit probes make an outer product. -/
theorem single_site_det {R : Type*} [CommRing R] (a b x y : R) :
    a*x*(b*y) - a*y*(b*x) = 0 := by ring

/-- Two split primes with a unit determinant must have independent depth
vectors and independent angular vectors, in the whole spectral quotient. -/
theorem two_site_det {R : Type*} [CommRing R] (a b c d x y u v : R) :
    (a*x+c*u)*(b*y+d*v) - (a*y+c*v)*(b*x+d*u) =
      (a*d-b*c)*(x*v-y*u) := by ring

theorem two_site_independence {R : Type*} [CommRing R]
    (a b c d x y u v : R)
    (h : IsUnit ((a*x+c*u)*(b*y+d*v) - (a*y+c*v)*(b*x+d*u))) :
    IsUnit (a*d-b*c) ∧ IsUnit (x*v-y*u) := by
  rw [two_site_det] at h
  obtain ⟨k, hk⟩ := h
  have e : (a*d-b*c)*(x*v-y*u)*(↑(k⁻¹) : R) = 1 := by
    rw [← hk, Units.mul_inv]
  constructor
  · exact IsUnit.of_mul_eq_one ((x*v-y*u)*(↑(k⁻¹) : R)) (by
      simpa only [mul_assoc] using e)
  · exact IsUnit.of_mul_eq_one ((a*d-b*c)*(↑(k⁻¹) : R)) (by
      rw [← mul_assoc, mul_comm (x*v-y*u) (a*d-b*c), e])

end Yamamura.Research.NoncircularProbeRank
