module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.CompleteLogTailDepth

open Polynomial Finset

/-- Pairing the indices in a complete harmonic block, before any reduction. -/
theorem paired_coeff {K : Type*} [Field K] (p j : K)
    (hj : j ≠ 0) (hpj : p-j ≠ 0) :
    1/j+1/(p-j) = p/(j*(p-j)) := by
  field_simp
  ring

/-- A fresh nonzero digit increment prohibits two adjacent zeros. -/
theorem no_adjacent_zero {K : Type*} [Field K] (a z j : K) (m : ℕ)
    (hz : z ≠ 0) (hj : j ≠ 0) : ¬ (a=0 ∧ a+z^m/j=0) := by
  rintro ⟨rfl,h⟩
  exact (div_ne_zero (pow_ne_zero _ hz) hj) (by simpa using h)

/-- Removing the common monomial leaves a polynomial of degree below the gap. -/
noncomputable def gapPolynomial {K : Type*} [Field K] (d : ℕ) (c : ℕ → K) : K[X] :=
  ∑ i ∈ range d, monomial i (c i)

theorem gap_degree {K : Type*} [Field K] (d : ℕ) (c : ℕ → K) :
    (gapPolynomial d c).natDegree ≤ d-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le (m:=i) (c i)).trans (by have := mem_range.mp hi; omega)

theorem gap_nonzero {K : Type*} [Field K] (d : ℕ) (c : ℕ → K)
    (hd : 0<d) (hc : c 0 ≠ 0) : gapPolynomial d c ≠ 0 := by
  intro h
  have he : (gapPolynomial d c).coeff 0 = c 0 := by
    rw [gapPolynomial, finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hne
      simp [coeff_monomial, hne]
    · intro h0
      exact (h0 (mem_range.mpr hd)).elim
  rw [h, coeff_zero] at he
  exact hc he.symm

/-- Two zero digits of the same orbit must differ by at least its residue degree plus one. -/
theorem gap_at_least_minpoly {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) (d : ℕ) (c : ℕ → K) (hd : 0<d) (hc : c 0 ≠ 0)
    (hg : aeval x (gapPolynomial d c)=0) :
    (minpoly K x).natDegree+1 ≤ d := by
  have H := natDegree_le_of_dvd (minpoly.dvd K x hg) (gap_nonzero d c hd hc)
  have G := gap_degree d c
  omega

/-- Each p-adic terminal digit family uses the indicated odd normalized valuation. -/
theorem valuation_parity (v a m : ℤ) (hv : ¬ Even v) (hm : Even m) :
    ¬ Even (v-a*m) := by
  rcases hm with ⟨k,hk⟩
  intro h
  apply hv
  rcases h with ⟨j,hj⟩
  exact ⟨j+a*k, by calc
    v = (v-a*m) + a*m := by ring
    _ = (j+a*k)+(j+a*k) := by rw [hj,hk]; ring⟩

open Mathlib.Tactic.Primality

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def p59Unit (r e : ℕ) : ℕ :=
  let p := 59
  let m := p^2
  let z := powMod r p m
  let L := (List.range (p-1)).foldl (fun a j ↦
    (a + powMod (j+1) (p*(p-1)-1) m * powMod z (j+1) m)%m) 0
  let tail := (List.range e).foldl (fun a j ↦
    (a + powMod (j+1) (p-2) p * powMod r (p-1-j) p)%p) 0
  (L/p + tail)%p

def p59Roots : List ℕ := [4,5,12,15,16,21,45,48]

theorem p59_unique_deeper :
    p59Roots.map (fun r ↦ p59Unit r 15) = [10,48,9,14,34,37,0,31] := by decide +kernel

theorem p59_eligible_orders :
    p59Roots.all (fun r ↦ powMod r 29 59 == 1) = true := by decide +kernel

theorem certificate_primes :
    (59:ℕ).Prime ∧ (83:ℕ).Prime ∧ (179:ℕ).Prime ∧
    (419:ℕ).Prime ∧ (443:ℕ).Prime ∧ (3511:ℕ).Prime := by norm_num

def boxOK (p d ban s a e k : ℕ) : Bool :=
  let n := s*s
  let g := p^(a+1)-n
  s%2==1 && s%d==0 && Nat.gcd s (p*ban)==1 &&
  (3≤a) && (1≤g) && (g≤p^a) && (g-1)/p^(a-2)==p*e &&
  (6*2^k≤4*n) && (4*n<7*2^k)

theorem anchor_boxes :
    boxOK 59 29 1 5479580015 10 15 64 = true ∧
    boxOK 83 41 23 3937321471 9 6 63 = true ∧
    boxOK 179 89 37 32866893734671 11 53 89 = true ∧
    boxOK 419 209 3 30799008911 7 258 69 = true ∧
    boxOK 443 221 5 359053881807283 10 55 96 = true ∧
    boxOK 3511 1755 1 533475406885216185 9 2256 117 = true := by decide +kernel

end Yamamura.Research.CompleteLogTailDepth
