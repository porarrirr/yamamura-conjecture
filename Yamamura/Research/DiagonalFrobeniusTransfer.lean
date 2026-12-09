module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Yamamura.Research.DiagonalFrobeniusTransfer

open scoped BigOperators

variable {G : Type*} [CommGroup G]

private theorem zpow_sum' {ι : Type*} (x : G) (J : Finset ι) (a : ι → ℤ) :
    x ^ (∑ j ∈ J, a j) = ∏ j ∈ J, x ^ a j := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih => simp [hj, ih, zpow_add]

/-- A signed polynomial in a Frobenius exponent splits into a product of
powers of its Frobenius iterates. -/
public theorem signed_exponent_transfer {ι : Type*} (x : G)
    (J : Finset ι) (p a : ι → ℤ) :
    ∏ j ∈ J, (x ^ p j) ^ a j = x ^ (∑ j ∈ J, p j * a j) := by
  rw [zpow_sum']
  exact Finset.prod_congr rfl (fun j _ => (zpow_mul x (p j) (a j)).symm)

/-- Product over a whole orbit removes the permutations and sums the signed
exponents. If all twisted orbit values are 1, so is this power of the orbit norm. -/
public theorem orbit_norm_transfer {ι η : Type*} [Fintype ι]
    (J : Finset η) (σ : η → Equiv.Perm ι) (x : ι → G) (a : η → ℤ)
    (h : ∀ i, ∏ j ∈ J, x (σ j i) ^ a j = 1) :
    (∏ i, x i) ^ (∑ j ∈ J, a j) = 1 := by
  classical
  calc
    (∏ i, x i) ^ (∑ j ∈ J, a j) = ∏ j ∈ J, (∏ i, x i) ^ a j :=
      zpow_sum' _ _ _
    _ = ∏ j ∈ J, ∏ i, x (σ j i) ^ a j := by
      apply Finset.prod_congr rfl
      intro j _
      rw [Finset.prod_zpow]
      congr 1
      exact (Equiv.prod_comp (σ j) x).symm
    _ = ∏ i, ∏ j ∈ J, x (σ j i) ^ a j := Finset.prod_comm
    _ = 1 := by simp [h]

/-- A base congruent to one modulo b can be divided by b after taking a
geometric block of b*k terms; no division in the residue field is used. -/
public theorem geometric_block_dvd (x b k : ℕ) (hx : 0 < x)
    (h : x ≡ 1 [MOD b]) :
    ∃ t : ℕ, x^(b*k) = 1+(x-1)*b*t := by
  have hs (n : ℕ) : (∑ j ∈ Finset.range n, x^j) ≡ n [MOD b] := by
    induction n with
    | zero => simp [Nat.ModEq]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      simpa using ih.add (h.pow n)
  obtain ⟨t, ht⟩ := Nat.modEq_zero_iff_dvd.mp
    ((hs (b*k)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right b k)))
  refine ⟨t, ?_⟩
  have hgeom := geom_sum_mul_add (x-1) (b*k)
  have hx' : x-1+1=x := by omega
  rw [hx', ht] at hgeom
  rw [← hgeom]
  ring

/-- When a nontrivial band root has order dividing the congruence modulus of
the square root, it evaluates the degree-n geometric polynomial to one. -/
public theorem geometric_unit_of_square_root_congruence {K : Type*} [Field K]
    (x : K) (q s k : ℕ) (hx : x ≠ 1) (hpow : x^q = 1) (hs : s = 1+q*k) :
    ∑ j ∈ Finset.range (s^2), x^j = 1 := by
  have hxs : x^s = x := by simp [hs, pow_add, pow_mul, hpow]
  have hxss : x^(s^2) = x := by rw [pow_two, pow_mul, hxs, hxs]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  rw [geom_sum_mul, hxss, one_mul]

/-- An admissible signed exponent is independent of the Kummer root chosen. -/
public theorem signed_kummer_choice {ι : Type*} (x ξ : G)
    (J : Finset ι) (p a : ι → ℤ) (q k : ℤ)
    (hξ : ξ ^ q = 1) (h : (∑ j ∈ J, p j * a j) = q*k) :
    (∏ j ∈ J, ((x*ξ) ^ p j) ^ a j) =
      ∏ j ∈ J, (x ^ p j) ^ a j := by
  rw [signed_exponent_transfer, signed_exponent_transfer, h, mul_zpow,
    zpow_mul ξ, hξ, one_zpow, mul_one]

/-- The rational diagonal construction works whenever b*d divides the exponent.
The denominator cancels in the integral exponent before any reduction in a field. -/
public theorem rational_diagonal_block (p b d L a : ℕ)
    (hp : 0 < p) (hb : 0 < b) (hm : p ≡ 1 [MOD b]) (hL : b*d ∣ L) :
    ∃ k : ℕ, 1+a*((p^L-1)/b) = 1+(p^d-1)*k := by
  obtain ⟨t, rfl⟩ := hL
  have hm' : p^d ≡ 1 [MOD b] := by simpa using hm.pow d
  obtain ⟨u, hu⟩ := geometric_block_dvd (p^d) b t (pow_pos hp _) hm'
  rw [show b*d*t = d*(b*t) by ring, pow_mul, hu]
  have hv : (1 + (p^d - 1)*b*u - 1)/b = (p^d-1)*u := by
    rw [show 1+(p^d-1)*b*u-1 = ((p^d-1)*u)*b by
      rw [add_comm, Nat.add_sub_cancel]; ring, Nat.mul_div_cancel _ hb]
  rw [hv]
  refine ⟨a*u, ?_⟩
  ring

/-- For the exact minus neighbor with even exponent, the whole Band-3 root
set is silent once its nontrivial roots satisfy the quadratic field order. -/
public theorem minus_even_neighbor_geometric_unit {K : Type*} [Field K]
    (x : K) (p j : ℕ) (hp : 0 < p) (hx : x ≠ 1) (h : x^(p^2-1)=1) :
    ∑ i ∈ Finset.range ((2*p^(2*j)-1)^2), x^i = 1 := by
  have hD : p^2-1 ∣ p^(2*j)-1 :=
    Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_right 2 j)
  obtain ⟨u, hu⟩ := hD
  apply geometric_unit_of_square_root_congruence x (p^2-1) _ (2*u) hx h
  have hp' : 0 < p^(2*j) := pow_pos hp _
  have he : p^(2*j) = 1+(p^2-1)*u := by omega
  rw [he]
  have eq : (2 : ℕ)*(1+(p^2-1)*u) = (1+(p^2-1)*(2*u))+1 := by ring
  rw [eq, Nat.add_sub_cancel]

/-- The minus and plus neighbor arms use digits three and four. -/
public theorem adjacent_band_bounds (p : ℕ) (hp : 5 ≤ p) :
    3*p^2 ≤ (2*p-1)^2 ∧ (2*p-1)^2 < 4*p^2 ∧
    4*p^2 ≤ (2*p+1)^2 ∧ (2*p+1)^2 < 5*p^2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h : 2*(5+t)-1 = 9+2*t := by omega
  rw [h]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

end Yamamura.Research.DiagonalFrobeniusTransfer
