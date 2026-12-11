module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.ReflectedHarmonicPrefix

open Polynomial

/-- Any reduced rational function of degree less than the characteristic
    that is invariant under unit translation is constant. -/
theorem small_shift_periodic_constant {F : Type*} [Field F] (p : ℕ) [CharP F p]
    (P Q : F[X]) (x : F) (hPQ : IsCoprime P Q) (hx : Q.eval x ≠ 0)
    (hP : P.natDegree < p) (hQ : Q.natDegree < p)
    (hstep : ∀ a, P.eval (a+1) * Q.eval a = P.eval a * Q.eval (a+1)) :
    P = C (P.eval x / Q.eval x) * Q := by
  let k := P.eval x / Q.eval x
  have hcop (a : F) (ha : Q.eval a = 0) : P.eval a ≠ 0 := by
    intro hb
    obtain ⟨U,V,hUV⟩ := hPQ
    have hz := congrArg (eval a) hUV
    simp [ha,hb] at hz
  have horbit : ∀ n : ℕ, Q.eval (x+(n:F)) ≠ 0 ∧ P.eval (x+(n:F)) = k*Q.eval (x+(n:F)) := by
    intro n
    induction n with
    | zero => simpa [k] using And.intro hx (div_mul_cancel₀ (P.eval x) hx).symm
    | succ n ih =>
      set a := x+(n:F)
      have hs := hstep a
      have hz : Q.eval (a+1) ≠ 0 := by
        intro h0
        have hh : P.eval (a+1)*Q.eval a = 0 := by simpa [h0] using hs
        exact hcop (a+1) h0 ((mul_eq_zero.mp hh).resolve_right ih.1)
      have hv : P.eval (a+1) = k*Q.eval (a+1) := by
        apply mul_right_cancel₀ ih.1
        rw [hs,ih.2]
        ring
      simpa only [Nat.cast_succ, ← add_assoc, a] using And.intro hz hv
  let f : Fin p → F := fun i ↦ x+((i:ℕ):F)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    exact CharP.natCast_injOn_Iio F p i.isLt j.isLt (add_left_cancel hij)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P (C k * Q) hf
  · intro i
    simpa [f] using (horbit i).2
  · simpa only [Fintype.card_fin] using
      max_lt hP ((natDegree_C_mul_le k Q).trans_lt hQ)

/-- A reduced comparison fraction cannot have a larger numerator than
    any equivalent representative of the same nonzero rational function. -/
theorem forced_numerator_degree {F : Type*} [Field F]
    (P Q U V : F[X]) (k : F) (hUV : IsCoprime U V) (hP : P ≠ 0)
    (heq : P*V = C k*(U*Q)) :
    U.natDegree ≤ P.natDegree := by
  apply natDegree_le_of_dvd _ hP
  apply hUV.dvd_of_dvd_mul_right
  refine ⟨C k*Q, ?_⟩
  rw [heq]
  ring

/-- A quotient-span window gives enough independent reflected pairs. -/
theorem enough_pairs (t q r c : ℤ) (h : ℤ)
    (hr : r ≤ q) (hh : h = q-1-(t-r)) (h0 : 0 ≤ h)
    (hc0 : r < c) (hc : c ≤ 2*(t-q)-3) :
    2*(h+2) < 2*r-c ∧ c-1 < t ∧ h < t-r+2 := by
  omega

/-- The two next layers still force saturation of the short numerator. -/
theorem extra_layers (t q r c h d : ℤ) (hr : r ≤ q)
    (hh : h = q-1-(t-r)) (h0 : 0 ≤ h) (hc0 : r < c)
    (hc : c ≤ 2*(t-q)-1) (hd : d<h) :
    2*(d+2) < 2*r-c ∧ c-1 < t ∧ d < t-r+2 := by
  omega

/-- The paired pole factors are polynomials in the single invariant z. -/
theorem reflection_products {F : Type*} [CommRing F] (x t r a : F) :
    let u := r+a-1
    let c := u+1
    let z := x*(u-x)
    ((r-x)*(x-a+1) = z-r*(a-1)) ∧
    ((t-x)*(t-u+x) = z+t*(t-u)) ∧
    ((x+1)*(c-x) = z+c) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem actual_control :
    127*76+69 = (9721:ℕ) ∧ 69 ≤ 2*(127-76)-3 ∧
    90510239319647 % 254 = 127 ∧
    6 * (2:ℕ)^92 ≤ 4*90510239319647^2 ∧
    4*90510239319647^2 < 7 * (2:ℕ)^92 ∧
    (9721-13)*(9721:ℕ)^6 ≤ 90510239319647^2 ∧
    90510239319647^2 < (9721-12)*(9721:ℕ)^6 := by norm_num

theorem torsion_control :
    243*153+178 = (37357:ℕ) ∧ 178 = 2*(243-153)-2 ∧
    153 % 3 = 0 ∧ 1393919523 % 54 = 27 ∧
    6 * (2:ℕ)^60 ≤ 4*1393919523^2 ∧
    4*1393919523^2 < 7 * (2:ℕ)^60 ∧
    (243*153+91)*(37357:ℕ)^3 ≤ 1393919523^2 ∧
    1393919523^2 < (243*153+92)*(37357:ℕ)^3 := by norm_num

end Yamamura.Research.ReflectedHarmonicPrefix
