import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Yamamura.Research.HigherBandFrobenius

/-- The normalized off-diagonal factors use the fourth and fifth powers mod the cubic. -/
def fourth {R : Type*} [CommRing R] (z : R) : R := -2*z^2-36*z+432

def fifth {R : Type*} [CommRing R] (z : R) : R := -28*z^2+468*z+216

def edge {R : Type*} [CommRing R] (i j : R) : R := fifth j - 3*fourth i

theorem fourth_eq {R : Type*} [CommRing R] (z : R)
    (h : z^3+4*z^2+18*z+108=0) : z^4 = fourth z := by
  unfold fourth
  linear_combination (z-4)*h

theorem fifth_eq {R : Type*} [CommRing R] (z : R)
    (h : z^3+4*z^2+18*z+108=0) : z^5 = fifth z := by
  unfold fifth
  linear_combination (z^2-4*z-2)*h

/-- Universal product relation: the three swap factors and the two oriented
    cycle factors each use exactly the six directed edges. -/
theorem swap_cycle_product {R : Type*} [CommRing R] (b c : R → R) (x y z : R) :
    ((b y-c x)*(b x-c y))*((b z-c y)*(b y-c z))*((b x-c z)*(b z-c x)) =
      ((b y-c x)*(b z-c y)*(b x-c z))*((b z-c x)*(b y-c z)*(b x-c y)) := by
  ring

/-- Coordinate reconstruction for the star-and-triangle cycle basis.
    The variables called "inward/outward" omit the distinguished vertex. -/
theorem star_coordinate {R : Type*} [AddCommGroup R] (toRoot fromRoot inward outward : R)
    (balanced : toRoot + outward = fromRoot + inward) :
    fromRoot = (toRoot - inward) + outward := by
  rw [sub_add_eq_add_sub, balanced, add_sub_cancel_right]

/-- For two periodic spaces sharing the constant vector, the sum of their
    zero-at-the-origin parts is the zero-at-the-origin part of their sum. -/
theorem periodic_vanishing_sup {k E : Type*} [Ring k] [AddCommGroup E] [Module k E]
    (A B : Submodule k E) (f : E →ₗ[k] k) (u : E)
    (huA : u ∈ A) (huB : u ∈ B) (hfu : f u = 1) :
    (A ⊓ LinearMap.ker f) ⊔ (B ⊓ LinearMap.ker f) = (A ⊔ B) ⊓ LinearMap.ker f := by
  refine le_antisymm (sup_le (inf_le_inf le_sup_left le_rfl)
    (inf_le_inf le_sup_right le_rfl)) ?_
  intro z hz
  rcases Submodule.mem_sup.mp hz.1 with ⟨x, hx, y, hy, rfl⟩
  have hzero : f x + f y = 0 := by
    simpa using LinearMap.mem_ker.mp hz.2
  apply Submodule.mem_sup.mpr
  refine ⟨x-f x • u, ⟨A.sub_mem hx (A.smul_mem _ huA), ?_⟩,
    y-f y • u, ⟨B.sub_mem hy (B.smul_mem _ huB), ?_⟩, ?_⟩
  · apply LinearMap.mem_ker.mpr
    simp [hfu]
  · apply LinearMap.mem_ker.mpr
    simp [hfu]
  · rw [sub_add_sub_comm, ← add_smul, hzero, zero_smul, sub_zero]

/-- At the diagonal offset, the changing band is controlled by the divisors
    of n-1. This is an integer identity, independent of primality. -/
theorem diagonal_edge_iff (n b q : ℤ) :
    n = (b+1)*q-b ↔ n-1 = (b+1)*(q-1) := by
  constructor <;> intro h <;> linear_combination h

theorem band_bound (s m q : ℤ) (hs : 1 ≤ s) (hm : 1 ≤ m)
    (hq : m ≤ q) (hedge : s^2 - 1 = m*(q-1)) : m ≤ s := by
  by_contra! ht
  have h1 : s+1 ≤ m := by omega
  have h2 : s ≤ q-1 := by omega
  have h3 := mul_le_mul h1 h2 (by omega : 0 ≤ s) (by omega : 0 ≤ m)
  nlinarith

theorem divide_shift (n b r q : ℤ) :
    n = (b+1)*q-r ↔ n-1+(r-b) = (b+1)*(q-1) := by
  constructor <;> intro h <;> linear_combination h

/-- Clearing the geometric sum denominator gives the exact exponent shift
    at any band or depth. No relation modulo a multiplicative period is used. -/
theorem edge_power_clear {R : Type*} [CommRing R] (a : R)
    (n r m q : ℕ) (h : n+r=m*q) :
    a^r*(a^n-1) = (a^q)^m-a^r := by
  rw [mul_sub, mul_one, ← pow_add, add_comm r n, h, mul_comm m q, pow_mul]

theorem split_diagonal {R : Type*} [CommRing R] (a : R) (b : ℕ) :
    a^(b+1)-a^b = a^b*(a-1) := by
  rw [pow_succ]
  ring

theorem split_next_even {R : Type*} [CommRing R] (a : R) (b : ℕ) :
    a^(b+1)-a^(b+2) = -(a^(b+1)*(a-1)) := by
  rw [show b+2=(b+1)+1 by omega, pow_succ]
  ring

theorem cubic_discriminant {R : Type*} [CommRing R] (a c : R)
    (h₁ : a^2+(c+4)*a+c^2+4*c+18=0) (h₂ : c^3+4*c^2+18*c+108=0) :
    (((a-(-4-a-c))*(a-c)*((-4-a-c)-c))^2) = (-220752) := by
  linear_combination (4*a^4 + 8*a^3*c + 32*a^3 - 15*a^2*c^2 - 8*a^2*c + 8*a^2 - 19*a*c^3 - 116*a*c^2 - 216*a*c - 224*a + 31*c^4 + 140*c^3 + 494*c^2 + 816*c + 1008)*h₁ + (-27*c^3 - 108*c^2 - 486*c + 1876)*h₂

theorem cycle_sum {R : Type*} [CommRing R] (a c : R)
    (h₁ : a^2+(c+4)*a+c^2+4*c+18=0) (h₂ : c^3+4*c^2+18*c+108=0) :
    (edge a (-4-a-c) * edge (-4-a-c) c * edge c a + edge (-4-a-c) a * edge a c * edge c (-4-a-c)) = (-28087378560) := by
  unfold edge fifth fourth
  linear_combination (7392*a^4 + 14784*a^3*c + 59136*a^3 - 32384*a^2*c^2 + 312144*a^2*c - 3793536*a^2 - 39776*a*c^3 + 93904*a*c^2 - 2899776*a*c - 15647232*a + 61952*c^4 + 277376*c^3 - 2811456*c^2 - 74316768*c + 595309824)*h₁ + (-54560*c^3 - 218240*c^2 - 982080*c + 64562016)*h₂

theorem cycle_difference {R : Type*} [CommRing R] (a c : R)
    (h₁ : a^2+(c+4)*a+c^2+4*c+18=0) (h₂ : c^3+4*c^2+18*c+108=0) :
    (edge a (-4-a-c) * edge (-4-a-c) c * edge c a - edge (-4-a-c) a * edge a c * edge c (-4-a-c)) = (-12667104*((a-(-4-a-c))*(a-c)*((-4-a-c)-c))) := by
  unfold edge fifth fourth
  linear_combination (11424*a^3*c - 89952*a^3 + 17136*a^2*c^2 - 66384*a^2*c - 539712*a^2 - 28560*a*c^3 + 89232*a*c^2 - 114240*a*c - 1953408*a - 17136*c^4 - 24288*c^3 + 254112*c^2 - 308544*c - 2467584)*h₁ + (34272*a*c^2 + 91392*a*c + 205632*a + 17136*c^3 + 114240*c^2 + 285600*c + 411264)*h₂

theorem transposition_numerator {R : Type*} [CommRing R] (a c : R)
    (h₁ : a^2+(c+4)*a+c^2+4*c+18=0) (h₂ : c^3+4*c^2+18*c+108=0) :
    (edge a (-4-a-c) * edge (-4-a-c) a) = (219768*c^2 + 1704672*c + 5621808) := by
  unfold edge fifth fourth
  linear_combination (484*a^2 + 484*a*c + 1936*a - 1156*c^2 - 19120*c - 148776)*h₁ + (988*c + 17320)*h₂

theorem transposition_denominator {R : Type*} [CommRing R] (a c : R)
    (h₁ : a^2+(c+4)*a+c^2+4*c+18=0) (h₂ : c^3+4*c^2+18*c+108=0) :
    ((a*(-4-a-c))^4*(a-3)*((-4-a-c)-3)) = (367416*c^2 + 2134512*c + 8643024) := by
  linear_combination (-a^8 - 4*a^7*c - 16*a^7 - 5*a^6*c^2 - 41*a^6*c - 57*a^6 - a^5*c^3 - 15*a^5*c^2 + 9*a^5*c + 212*a^5 + a^4*c^4 + 18*a^4*c^3 + 152*a^4*c^2 + 734*a^4*c + 914*a^4 - a^3*c^5 - 11*a^3*c^4 - 87*a^3*c^3 - 376*a^3*c^2 - 1340*a^3*c - 3120*a^3 - 4*a^2*c^5 - 42*a^2*c^4 - 318*a^2*c^3 - 958*a^2*c^2 - 2244*a^2*c + 1404*a^2 + a*c^7 + 19*a*c^6 + 207*a*c^5 + 1408*a*c^4 + 6640*a*c^3 + 21324*a*c^2 + 44172*a*c + 50544*a - c^8 - 19*c^7 - 225*c^6 - 1678*c^5 - 9286*c^4 - 36084*c^3 - 104652*c^2 - 192456*c - 227448)*h₁ + (c^7 + 19*c^6 + 225*c^5 + 1570*c^4 + 7666*c^3 + 20208*c^2 + 27756*c - 42120)*h₂

theorem transposition_ratio {R : Type*} [CommRing R] (c : R)
    (h₂ : c^3+4*c^2+18*c+108=0) :
    (72900 * (219768*c^2+1704672*c+5621808)) = ((-653*c^2+77*c+42346)*(367416*c^2+2134512*c+8643024)) := by
  linear_combination (239922648*c + 405854712)*h₂

private def distinctFactors (m : ℕ) : ℕ × ℕ :=
  match m with
  | 3 => (19, 41)
  | 4 => (7, 37)
  | 6 => (3, 1861)
  | 8 => (2, 11)
  | 12 => (5, 67)
  | 24 => (2, 3)
  | 53 => (7, 271)
  | 79 => (19, 67)
  | 106 => (13, 73)
  | 158 => (7, 13)
  | 159 => (3, 211)
  | 212 => (5, 19)
  | 237 => (5, 17)
  | 316 => (11, 29)
  | _ => (2, 3)

set_option maxHeartbeats 1500000 in
private theorem factors_check (m : ℕ) (hm₀ : 3 ≤ m) (hm₁ : m ≤ 317) :
    m ∣ 100488 →
      let (p, q) := distinctFactors m
      Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
        p ∣ (100488 / m + 1) ∧ q ∣ (100488 / m + 1) := by
  interval_cases m <;> norm_num [distinctFactors]

/-- No prime-power candidate at the diagonal offset for the Q3 degree 317²,
    even if the band and depth are allowed to vary. -/
theorem no_diagonal_317 (m p e : ℕ) (hm : 3 ≤ m) (hmq : m ≤ p^e)
    (hp : Nat.Prime p) (h : 100488 = m*(p^e-1)) : False := by
  have he : p^e ≥ 1 := by omega
  have hb : m ≤ 317 := by
    have h' : (317 : ℤ)^2 - 1 = (m : ℤ)*((p^e : ℕ) - 1 : ℤ) := by
      have ht := congrArg (fun z : ℕ => (z : ℤ)) h
      rw [Nat.cast_mul, Nat.cast_sub he] at ht
      norm_num at ht ⊢
      exact ht
    exact_mod_cast (band_bound 317 m (p^e) (by norm_num) (by exact_mod_cast (show 1 ≤ m by omega))
      (by exact_mod_cast hmq) h')
  have hd : m ∣ 100488 := ⟨p^e-1, h⟩
  have hdiv : 100488 / m + 1 = p^e := by
    rw [h, Nat.mul_div_cancel_left _ (by omega : 0 < m)]
    omega
  obtain ⟨ha, hb, hab, had, hbd⟩ := factors_check m hm hb hd
  rw [hdiv] at had hbd
  exact hab ((Nat.prime_eq_prime_of_dvd_pow ha hp had).trans
    (Nat.prime_eq_prime_of_dvd_pow hb hp hbd).symm)

theorem escape_317_shape :
    (317 : ℕ)^2 = 259*389-262 ∧ 262-258 = 4 ∧
      6*2^16 ≤ 4*(317 : ℕ)^2 ∧ 4*(317 : ℕ)^2 < 7*2^16 := by norm_num

theorem escape_317_character : (363 : ℕ)^194 % 389 = 388 := by norm_num

end Yamamura.Research.HigherBandFrobenius
