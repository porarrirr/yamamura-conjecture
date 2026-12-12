import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic

namespace Yamamura.Research.AnchorBezoutCrossCut

open Polynomial

/-- A unit-ideal certificate valid over a possibly composite modulus stays
valid in every residue field receiving a map from that coefficient ring. -/
theorem no_common_root_of_bezout
    {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) (z : S) (F G B C : R[X])
    (h : B * F + C * G = 1) (hF : F.eval₂ φ z = 0) :
    G.eval₂ φ z ≠ 0 := by
  intro hG
  have h1 := congrArg (Polynomial.eval₂RingHom φ z) h
  simp only [map_add, map_mul, map_one] at h1
  change B.eval₂ φ z * F.eval₂ φ z + C.eval₂ φ z * G.eval₂ φ z = 1 at h1
  rw [hF,hG,mul_zero,mul_zero,add_zero] at h1
  exact zero_ne_one h1

/-- Over an arbitrary residue characteristic, even a nonnormalized constant
Bézout output suffices if that constant is a unit. -/
theorem normalize_unit_certificate
    {R : Type*} [CommRing R] (F G B C : R[X]) (u : Rˣ)
    (h : B * F + C * G = Polynomial.C (u : R)) :
    ∃ B' C' : R[X], B' * F + C' * G = 1 := by
  refine ⟨Polynomial.C ((u⁻¹ : Rˣ) : R) * B,
    Polynomial.C ((u⁻¹ : Rˣ) : R) * C, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul]
  simp

/-- Separate recursive modulus leaves need only cover the prime support.
They need not be coprime. -/
theorem prime_support_split (p a b M : ℕ) (hp : Nat.Prime p) (h : M = a*b) :
    p ∣ M ↔ p ∣ a ∨ p ∣ b := by
  rw [h, hp.dvd_mul]

end Yamamura.Research.AnchorBezoutCrossCut
