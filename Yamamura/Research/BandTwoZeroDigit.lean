module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace Yamamura.Research.BandTwoZeroDigit

/-- Exact two-term expansion at the Teichmüller lift of -2, with the
factor of 2 left intact to work over every commutative ring. -/
theorem two_top_linear {R : Type*} [CommRing R] (p t : R) :
    2*(-2+p*t)+(-2+p*t)^2 = -2*p*t+p^2*t^2 := by
  ring

/-- The Fermat quotient of -2 cancels against the complete row. -/
theorem complete_row_cancellation {R : Type*} [CommRing R]
    (t u L H k : R) (h : L= -t-u) :
    -t-L+4*H+k = u+4*H+k := by
  rw [h]
  ring

/-- Relative to the fixed prior prefix the value at fresh digits two
apart is equal only at the exceptional pair 0 and 2. -/
theorem two_digit_gap {K : Type*} [Field K] (c : K)
    (h₁ : c+1 ≠ 0) (h₂ : c+2 ≠ 0) :
    1/(c+1)-2/(c+2) = -c/((c+1)*(c+2)) := by
  field_simp
  ring

/-- Shift and concatenate geometric power moments before any modular
reduction. This is the exact step of the binary moment tree. -/
theorem moment_append {R : Type*} [CommSemiring R]
    (z : R) (a b k : ℕ) :
    (∑ i ∈ Finset.range (a+b), (i:R)^k*z^i) =
      (∑ i ∈ Finset.range a, (i:R)^k*z^i) +
       z^a * ∑ i ∈ Finset.range b, ((a:R)+(i:R))^k*z^i := by
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.cast_add, pow_add]
  ac_rfl

/-- Expand a shifted moment via lower moments; no denominator or
field hypothesis is needed. -/
theorem moment_binomial {R : Type*} [CommSemiring R]
    (z : R) (a b k : ℕ) :
    (∑ i ∈ Finset.range b, ((a:R)+(i:R))^k*z^i) =
      ∑ j ∈ Finset.range (k+1), ((a:R)^j*(k.choose j:R)) *
        (∑ i ∈ Finset.range b, (i:R)^(k-j)*z^i) := by
  simp_rw [add_pow, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ac_rfl

/-- The normalized discriminant valuation has the parity of the common
contact depth: the denominator and degree corrections are even and the
wild multiplicity is odd. -/
theorem parity_wild_normalization (p n a d : ℤ) (v : ℕ)
    (hp : p ≡ 1 [ZMOD 2]) (hn : n ≡ 1 [ZMOD 2])
    (hv : (v:ℤ) ≡ 0 [ZMOD 2]) :
    (v:ℤ)-a*(n-1)+p^v*d ≡ d [ZMOD 2] := by
  have ha : a*(n-1) ≡ 0 [ZMOD 2] := by
    have h := (Int.ModEq.refl a).mul (hn.sub (Int.ModEq.refl 1))
    simpa using h
  have hd : p^v*d ≡ d [ZMOD 2] := by
    have h := (hp.pow v).mul (Int.ModEq.refl d)
    simpa using h
  simpa using (hv.sub ha).add hd

/-- The actual degree at prime 11 includes a genuine even-depth
local-square case; these are arithmetic checks, not harmonic lifts. -/
example :
    (1895 : ℕ)^2 = 3591025 ∧ (3 : ℕ)^2 % 11 = 9 ∧
    6*2097152 < 4*3591025 ∧ 4*3591025 < 7*2097152 := by decide

/-- The usual alternating binomial row just below a prime, derived
from the exact adjacent-coefficient identity. -/
theorem choose_pred_prime (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk0 : k < p := by omega
    have hk1 : k+1 ≤ p := by omega
    have hn : ((k+1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      exact (Nat.not_dvd_of_pos_of_lt (by omega) hk)
        ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have he := congrArg (fun x : ℕ => (x : ZMod p))
      (Nat.choose_succ_right_eq (p-1) k)
    rw [Nat.cast_mul, Nat.cast_mul, ih hk0] at he
    have hd : ((p-1-k : ℕ) : ZMod p) = -((k+1 : ℕ) : ZMod p) := by
      rw [show p-1-k=p-(k+1) by omega, Nat.cast_sub hk1]
      simp
    rw [hd] at he
    apply mul_right_cancel₀ hn
    rw [pow_succ]
    calc
      _ = (-1 : ZMod p)^k * -((k+1 : ℕ) : ZMod p) := he
      _ = _ := by ring

/-- The divided middle binomial coefficient supplies the finite-log
coefficient, with no division by p inside the finite field. -/
theorem choose_div_prime_mul (p : ℕ) [hp : Fact p.Prime] (k : ℕ)
    (hk0 : k ≠ 0) (hk : k < p) :
    ((p.choose k / p : ℕ) : ZMod p) * (k : ZMod p) = (-1)^(k-1) := by
  have hd := hp.out.dvd_choose_self hk0 hk
  have h1 : p-1+1=p := by omega
  have e := Nat.choose_mul_succ_eq (p-1) k
  rw [h1] at e
  have ee : (p.choose k/p)*(p-k)=(p-1).choose k := by
    apply Nat.mul_left_cancel hp.out.pos
    calc
      p*((p.choose k/p)*(p-k)) = (p.choose k)*(p-k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm p, Nat.div_mul_cancel hd]
      _ = p*((p-1).choose k) := by simpa [Nat.mul_comm] using e.symm
  have e' := congrArg (fun x : ℕ => (x : ZMod p)) ee
  rw [Nat.cast_mul, Nat.cast_sub hk.le, choose_pred_prime p k hk] at e'
  simp only [ZMod.natCast_self, zero_sub] at e'
  have hpow : (-1 : ZMod p)^k = -((-1 : ZMod p)^(k-1)) := by
    rw [show k=k-1+1 by omega, pow_succ]
    simp
  rw [hpow, mul_neg, neg_inj] at e'
  exact e'

/-- The quotient of the middle binomial terms by p equals the finite
logarithm coefficientwise modulo p. -/
theorem finite_log_coefficients (p : ℕ) [hp : Fact p.Prime] (x : ZMod p) :
    (∑ i ∈ Finset.range (p-1),
      (-1 : ZMod p)^i * ((p.choose (i+1)/p : ℕ) : ZMod p)*x^(i+1)) =
      ∑ i ∈ Finset.range (p-1), x^(i+1) / ((i+1 : ℕ) : ZMod p) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h : i+1 < p := by
    have hi' := Finset.mem_range.mp hi
    omega
  have hn : ((i+1 : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt (by omega) h)
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  apply (eq_div_iff hn).mpr
  have he := choose_div_prime_mul p (i+1) (by omega) h
  simp only [Nat.add_sub_cancel] at he
  calc
    _ = ((-1 : ZMod p)^i *
      (((p.choose (i+1)/p : ℕ) : ZMod p) * ((i+1 : ℕ) : ZMod p))) * x^(i+1) := by
        ring
    _ = _ := by
      rw [he, ← pow_add, ← two_mul, pow_mul]
      simp

/-- Each deep wild layer contributes odd norm valuation at either of the
two possible angular orders for a rational split Band-2 root. -/
theorem deep_layer_parity (p k W r : ℕ) (hp : p%2=1) (hr : r%2=1) :
    ((p-1)*p^k*W+p^k*r)%2=1 := by
  have hp0 : (p-1)%2=0 := by omega
  have hp1 : p^k%2=1 := by rw [Nat.pow_mod, hp]; simp
  rw [Nat.add_mod, Nat.mul_mod ((p-1)*p^k), Nat.mul_mod (p-1),
      Nat.mul_mod (p^k) r]
  simp [hp0,hp1,hr]

/-- The angular third derivative is the first weighted power moment when
the ordinary and inverse-weighted geometric sums vanish. -/
theorem angular_third_weight {K : Type*} [Field K] (b : K) (hb : b≠0) :
    (b-1)*(b-2)/b=b-3+2/b := by
  field_simp
  ring

/-- Independently check the two-coordinate unit norm on an irreducible
Band-3 branch. -/
theorem quadratic_residue_norm {R : Type*} [CommRing R]
    (x y a b u v : R) (h₁ : x+y= -a) (h₂ : x*y=b) :
    (u+v*x)*(u+v*y)=u^2-a*u*v+b*v^2 := by
  linear_combination (u*v)*h₁+(v^2)*h₂

example : (56871 : ℕ)^2 = 3234310641 ∧
    (38 : ℕ)^89 % 179 = 178 := by decide

/-- At a tame prime below (q^2) the leading band is strictly shorter
than q. It is less than p, and if p>q its denominator already exceeds q. -/
theorem tame_prime_square_short {p q P : ℕ}
    (hP : p ≤ P) (hpq : p ≠ q) (hb : q*q/P < p) (hq : 0<q) :
    q*q/P < q := by
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · exact hb.trans h
  · have hp0 : 0 < P := hq.trans (h.trans_le hP)
    apply (Nat.div_lt_iff_lt_mul hp0).mpr
    exact Nat.mul_lt_mul_of_pos_left (h.trans_le hP) hq

/-- In the maximal odd parent degree there is room for only one
geometric Frobenius orbit across both conductors. -/
theorem no_two_maximal_odd_orbits {q f b c : ℕ}
    (hq : q=2*f+1) (hb : b<q) (hf : 0<f) (hc : c*f≤b-1) : c≤1 := by
  by_contra! h
  have hs := Nat.mul_le_mul_right f h
  omega

end Yamamura.Research.BandTwoZeroDigit
