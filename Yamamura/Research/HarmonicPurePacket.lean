import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-! Algebra and valuation-index bookkeeping for the pure prime-power packet.
The local cyclotomic valuation comparison is proved in the strategy note. -/
namespace Yamamura.Research.HarmonicPurePacket

section
variable {R : Type*} [CommRing R]

theorem reciprocal_shift (x y d : R) (hy : x * y = 1) (hd : d^2 = 0) :
    (x+d) * (y-d*y^2) = 1 := by
  linear_combination (1-d*y) * hy - y^2 * hd

open scoped BigOperators in
/-- Summing the linear reciprocal correction over a complete block kills it
    as soon as the sum of shifts vanishes. -/
theorem sum_reciprocal_shifts {ι : Type*} (s : Finset ι) (x y : R)
    (d z : ι → R) (hy : x*y = 1) (hd : ∀ i ∈ s, d i ^ 2 = 0)
    (hz : ∀ i ∈ s, (x + d i) * z i = 1) (hs : ∑ i ∈ s, d i = 0) :
    ∑ i ∈ s, z i = (s.card : R) * y := by
  calc
    ∑ i ∈ s, z i = ∑ i ∈ s, (y-d i*y^2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hinv := reciprocal_shift x y (d i) hy (hd i hi)
      linear_combination (y-d i*y^2) * hz i hi - z i * hinv
    _ = (s.card : R) * y := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hs, zero_mul, sub_zero]
      simp [nsmul_eq_mul]

end

/-- q^(j-1)(q-1) times the integer part, plus the possible ramified
    fractional contribution. -/
def exponent (q j h e V : ℕ) :=
  q^(j-1) * (q-1) * min V (e+2*h-1) + if e+2*h ≤ V then q^(j-1) else 0

theorem exponent_mod_two (q j h e V : ℕ) (hq : q % 2 = 1) :
    exponent q j h e V % 2 = if e+2*h ≤ V then 1 else 0 := by
  have h1 : (q-1) % 2 = 0 := by omega
  have hp : q^(j-1) % 2 = 1 := by simp [Nat.pow_mod, hq]
  unfold exponent
  split <;> simp [Nat.add_mod, Nat.mul_mod, h1, hp]

theorem active_layers (J e V : ℕ) :
    (Finset.range J).filter (fun h => e+2*(h+1) ≤ V) = Finset.range (min J ((V-e)/2)) := by
  ext h
  simp [Finset.mem_filter]
  omega

open scoped BigOperators in
theorem packet_mod_two (q J e V : ℕ) (hq : q % 2 = 1) :
    (∑ h ∈ Finset.range J, exponent q (J-h) (h+1) e V) % 2 =
      min J ((V-e)/2) % 2 := by
  have sum_mod (s : Finset ℕ) :
      (∑ h ∈ s, exponent q (J-h) (h+1) e V) % 2 =
        (∑ h ∈ s, (if e+2*(h+1) ≤ V then 1 else 0 : ℕ)) % 2 := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert h s hh ih =>
      rw [Finset.sum_insert hh, Finset.sum_insert hh,
        Nat.add_mod, exponent_mod_two _ _ _ _ _ hq, ih]
      split <;> omega
  rw [sum_mod, ← Finset.sum_filter, active_layers]
  simp

/-- A closed finite reciprocal tree bounds every index with positive
harmonic valuation once the parent rule is supplied. -/
theorem parent_prune (q B C : ℕ) (hq : 1 < q) (hB : q*(C+1) ≤ B+1)
    (P : ℕ → Prop) (parent : ∀ n, P n → P (n/q))
    (finite : ∀ n ≤ B, P n → n ≤ C) : ∀ n, P n → n ≤ C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : n ≤ B
    · exact finite n h hn
    have hn0 : 0 < n := by omega
    have hn' : n/q < n := Nat.div_lt_self hn0 hq
    have ha := ih (n/q) hn' (parent n hn)
    have ht : n/q < C+1 := by omega
    have hf : n < (C+1)*q := (Nat.div_lt_iff_lt_mul (by omega)).mp ht
    rw [Nat.mul_comm] at hf
    omega

def clearedH (D n : ℕ) : ℕ :=
  ((List.range n).map (fun i => D/(i+1))).sum

theorem ternary_finite :
    (List.range 69).filter (fun n => clearedH 79211881234889091923261227200 n % 81 = 0)
      = [0,2,7,22] := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem quinary_finite :
    (List.range 125).filter (fun n => clearedH 10514768575588513054648621420819083891762891880353600 n % 125 = 0)
      = [0,4,20,24] := by decide

theorem band_three_five (x : ZMod 5) :
    x + 3*x^2 + 2*x^3 = x*(x+1)*(2*x+1) := by ring

theorem band_four_five (x : ZMod 5) :
    x + 3*x^2 + 2*x^3 + 4*x^4 = 4*x*(x-1)*(x^2-x+1) := by
  have hz : (5 : ZMod 5) = 0 := by decide
  linear_combination (x-x^2+2*x^3) * hz

end Yamamura.Research.HarmonicPurePacket
