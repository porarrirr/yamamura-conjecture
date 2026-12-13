module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.Anchor231LocalDigits

/-- Finite inverse search, used only at the explicit small moduli below. -/
def invResidue (m a : ℕ) : ℕ :=
  ((List.range m).find? (fun r => (r * a) % m == 1)).getD 0

def topIndices (b : ℕ) : List ℕ := (List.range b).map (· + 1)

def nextIndices (p c : ℕ) : List ℕ :=
  (topIndices c).filter (fun i => i % p != 0)

def twoBandResidue (p b c : ℕ) : ℕ :=
  (((topIndices b).map (invResidue (p * p))).sum +
    p * ((nextIndices p c).map (invResidue p)).sum) % (p * p)

def allInverseChecks (p b c : ℕ) : Bool :=
  (topIndices b).all (fun i => (i * invResidue (p * p) i) % (p * p) == 1) &&
  (nextIndices p c).all (fun i => (i * invResidue p i) % p == 1)

/-- Explicit residues of the two upper denominator bands at the degree primes. -/
theorem degree_prime_identity_digits :
    allInverseChecks 3 2 8 = true ∧ twoBandResidue 3 2 8 = 6 ∧
    allInverseChecks 7 3 22 = true ∧ twoBandResidue 7 3 22 = 17 ∧
    allInverseChecks 11 3 40 = true ∧ twoBandResidue 11 3 40 = 22 := by
  decide

/-- At the degree-7 prime the quadratic relation is x² = 4+2x. -/
def quadCoordinates : ℕ → ZMod 7 × ZMod 7
  | 0 => (1, 0)
  | n+1 => let u := quadCoordinates n; (4*u.2, u.1 + 2*u.2)

theorem seven_quad_powers :
    quadCoordinates 3 = (1, 1) ∧
    quadCoordinates 33 = (0, 4) ∧
    quadCoordinates 48 = (1, 0) := by
  decide

theorem seven_quad_discriminant :
    ∀ u : ZMod 7, u^2 ≠ 3 := by decide

/-- Evaluation of the quadratic recurrence in any characteristic-seven ring. -/
theorem quadCoordinates_eval {R : Type*} [CommRing R] [CharP R 7]
    (x : R) (hx : x*x = 4+2*x) (n : ℕ) :
    x^n = ZMod.cast (quadCoordinates n).1 + ZMod.cast (quadCoordinates n).2 * x := by
  induction n with
  | zero => simp [quadCoordinates]
  | succ n ih =>
      rw [pow_succ, ih]
      change _ = ZMod.cast (4*(quadCoordinates n).2) +
        ZMod.cast ((quadCoordinates n).1 + 2*(quadCoordinates n).2)*x
      have h4 : (ZMod.cast (4 : ZMod 7) : R) = 4 := ZMod.cast_natCast' 4
      have h2 : (ZMod.cast (2 : ZMod 7) : R) = 2 := ZMod.cast_natCast' 2
      rw [ZMod.cast_mul', ZMod.cast_add', ZMod.cast_mul', h4, h2]
      calc
        _ = ZMod.cast (quadCoordinates n).1*x + ZMod.cast (quadCoordinates n).2*(x*x) := by ring
        _ = _ := by rw [hx]; ring

/-- The reduced root power and the tame exponent at the actual p=7 fibre. -/
theorem seven_quadratic_exponents {R : Type*} [CommRing R] [CharP R 7]
    (x : R) (hx : x*x = 4+2*x) : x^3 = 1+x ∧ x^48 = 1 ∧ x^1089 = 4*x := by
  have hx48 : x^48 = 1 := by
    simpa [seven_quad_powers.2.2] using quadCoordinates_eval x hx 48
  have hx33 : x^33 = 4*x := by
    have h4 : (ZMod.cast (4 : ZMod 7) : R) = 4 := ZMod.cast_natCast' 4
    simpa [seven_quad_powers.2.1, h4] using quadCoordinates_eval x hx 33
  refine ⟨?_, hx48, ?_⟩
  · simpa [seven_quad_powers.1] using quadCoordinates_eval x hx 3
  · rw [show (1089 : ℕ) = 48 * 22 + 33 by decide, pow_add, pow_mul, hx48, one_pow, one_mul, hx33]

/-- Norm values of the numerator and denominator at the tame quadratic roots. -/
theorem seven_regular_value_control :
    ((-1 : ZMod 7)^2 + 2*(-1)*4 + 3*4^2) = 6 ∧
    ((-1 : ZMod 7)^2 + 2*(-1)*1 + 3*1^2) = 2 ∧
    (5 : ZMod 7)^2 * 6 = 5*2 ∧
    (5 : ZMod 7)^3 = 6 := by decide

/-- In the degree-3 prime reduction the only possible tame contact is the identity. -/
theorem three_band_nonidentity {K : Type*} [Field K] [CharP K 3]
    (x : K) (hx : x ^ (5929 : ℕ) = 1) (hx1 : x ≠ 1) :
    x + 2*x^2 ≠ 0 := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hf : x + 2*x^2 = x*(1-x) := by
    calc
      _ = x*(1-x) + (3 : K)*x^2 := by ring
      _ = _ := by rw [h3, zero_mul, add_zero]
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  rw [hf]
  exact mul_ne_zero hx0 (sub_ne_zero.mpr hx1.symm)

/-- The second zero of the degree-11 prime band cannot have tame order. -/
theorem eleven_band_nonidentity {K : Type*} [Field K] [CharP K 11]
    (x : K) (hx : x ^ (441 : ℕ) = 1) (hx1 : x ≠ 1) :
    x + 6*x^2 + 4*x^3 ≠ 0 := by
  have h11 : (11 : K) = 0 := CharP.cast_eq_zero K 11
  have hf : x+6*x^2+4*x^3 = x*(1-x)*(1-4*x) := by
    calc
      _ = x*(1-x)*(1-4*x) + (11 : K)*x^2 := by ring
      _ = _ := by rw [h11, zero_mul, add_zero]
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have h4 : (4 : K)^5 = 1 := by
    have h0 : (4 : ZMod 11)^5 = 1 := by decide
    have h := congrArg (fun a : ZMod 11 => (ZMod.cast a : K)) h0
    have hd : (ZMod.cast (4 : ZMod 11) : K) = 4 := ZMod.cast_natCast' 4
    simpa only [ZMod.cast_pow', ZMod.cast_one', hd] using h
  have h4big : (4 : K)^441 = 4 := by
    rw [show (441 : ℕ) = 5*88+1 by decide, pow_add, pow_mul, h4, one_pow, one_mul, pow_one]
  have h4ne : (4 : K) ≠ 1 := by
    intro h
    have hz : ((3 : ℕ) : K) = 0 := by
      calc
        _ = (4 : K)-1 := by ring
        _ = 0 := by rw [h, sub_self]
    exact (by decide : ¬ (11 : ℕ) ∣ 3) ((CharP.cast_eq_zero_iff K 11 3).mp hz)
  rw [hf]
  apply mul_ne_zero (mul_ne_zero hx0 (sub_ne_zero.mpr hx1.symm))
  intro h
  have h' : 4*x = 1 := (sub_eq_zero.mp h).symm
  apply h4ne
  calc
    (4 : K) = (4 : K)^441 := h4big.symm
    _ = (4*x)^441 := by rw [mul_pow, hx, mul_one]
    _ = 1 := by rw [h', one_pow]

/-- At the degree-7 prime even the identity is not a tame contact. -/
theorem seven_band_no_contact {K : Type*} [Field K] [CharP K 7]
    (x : K) (hx : x ^ (1089 : ℕ) = 1) :
    x + 4*x^2 + 5*x^3 ≠ 0 := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have h7 : (7 : K) = 0 := CharP.cast_eq_zero K 7
  have h5 : (5 : K) ≠ 0 := fun h =>
    (by decide : ¬ (7 : ℕ) ∣ 5) ((CharP.cast_eq_zero_iff K 7 5).mp h)
  intro h
  have hu : (x*x-(4+2*x))*5 = 0 := by
    have hprod : x*(1+4*x+5*x^2) = 0 := by
      calc
        _ = x + 4*x^2 + 5*x^3 := by ring
        _ = 0 := h
    have hev : 1+4*x+5*x^2 = 0 := (mul_eq_zero.mp hprod).resolve_left hx0
    calc
      _ = (1+4*x+5*x^2) - (7 : K)*(3+2*x) := by ring
      _ = 0 := by rw [hev, h7, zero_mul, sub_zero]
  have hr : x*x = 4+2*x := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right h5)
  have h4x : 4*x = 1 := (seven_quadratic_exponents x hr).2.2.symm.trans hx
  have h8 : (2 : K)*4 = 1 := by
    calc
      _ = (7 : K)+1 := by ring
      _ = 1 := by rw [h7, zero_add]
  have hx2 : x = 2 := by
    calc
      x = 1*x := (one_mul x).symm
      _ = (2*4)*x := by rw [h8]
      _ = 2 := by rw [mul_assoc, h4x, mul_one]
  have h0 : (4 : K) = 8 := by
    calc
      _ = (2 : K)*2 := by ring
      _ = 4+2*2 := by simpa only [hx2] using hr
      _ = _ := by ring
  have hz : ((4 : ℕ) : K) = 0 := by
    calc
      _ = (8 : K)-4 := by ring
      _ = 0 := by rw [← h0, sub_self]
  exact (by decide : ¬ (7 : ℕ) ∣ 4) ((CharP.cast_eq_zero_iff K 7 4).mp hz)

def bandResidue (p b x : ℕ) : ℕ :=
  ((topIndices b).map (fun i => (invResidue p i * (x^i % p)) % p)).sum % p

/-- Actual tame contacts at 43 and the nonzero normalized sign digits. This
checks the arithmetic products, not exclusion of further geometric roots. -/
theorem fortyThree_contact_sign_control :
    bandResidue 43 28 15 = 0 ∧ bandResidue 43 28 35 = 0 ∧
    (15 : ZMod 43)^21 = 1 ∧ (35 : ZMod 43)^21 = 1 ∧
    (21 : ZMod 43)*36*41 = 36 ∧ (36 : ZMod 43)^21 = 1 ∧
    (-(36*41) : ZMod 43)^21 = -1 ∧
    (((1-15)*(1-35)) : ZMod 43)^21 = -1 := by
  decide

end Yamamura.Research.Anchor231LocalDigits
