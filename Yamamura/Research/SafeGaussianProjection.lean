module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.Basic

@[expose] public section
namespace Yamamura.Research.SafeGaussianProjection

/-- The fixed tensor of the two odd vectors vanishes if one orbit vanishes.
The sign is absorbed in the square root of the quadratic Gauss sum. -/
theorem gram_zero {R : Type*} [CommRing R] {I : Type*}
    (q t : R) (d b : I → R) (ht : t ^ 2 = -q)
    (hp : ∀ i, b i = t * d i) (i j : I) :
    q * d i * d j + b i * b j = 0 := by
  rw [hp i, hp j]
  calc
    q * d i * d j + t * d i * (t * d j) = (q + t ^ 2) * (d i * d j) := by ring
    _ = 0 := by rw [ht, add_neg_cancel, zero_mul]

/-- Over a field the tensor cut also reconstructs a single global sign. -/
theorem gram_converse {K : Type*} [Field K] {I : Type*}
    (q t : K) (d b : I → K) (ht : t ^ 2 = -q) (ht0 : t ≠ 0)
    (hg : ∀ i j, q * d i * d j + b i * b j = 0) :
    (∀ i, b i = t * d i) ∨ (∀ i, b i = -t * d i) := by
  classical
  by_cases hz : ∃ i, d i ≠ 0
  · obtain ⟨i, hi⟩ := hz
    have hcell := hg i i
    have hp : (b i - t * d i) * (b i + t * d i) = 0 := by
      calc
        _ = b i * b i - t ^ 2 * d i * d i := by ring
        _ = 0 := by rw [ht]; linear_combination hcell
    rcases mul_eq_zero.mp hp with h | h
    · left
      have hb : b i = t * d i := sub_eq_zero.mp h
      intro j
      have hm := hg i j
      have hq : q = -(t ^ 2) := by rw [ht, neg_neg]
      rw [hb, hq] at hm
      have hp' : (t * d i) * (b j - t * d j) = 0 := by linear_combination hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp').resolve_left (mul_ne_zero ht0 hi))
    · right
      have hb : b i = -t * d i := by linear_combination h
      intro j
      have hm := hg i j
      rw [hb] at hm
      have hq : q = -(t ^ 2) := by rw [ht, neg_neg]
      rw [hq] at hm
      have hp' : (t * d i) * (b j - -t * d j) = 0 := by linear_combination -hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp').resolve_left (mul_ne_zero ht0 hi))
  · left
    intro j
    have hd : d j = 0 := by by_contra hc; exact hz ⟨j, hc⟩
    have h := hg j j
    simp [hd] at h ⊢
    exact h

theorem gram_minor {R : Type*} [CommRing R] (q a b c d : R) :
    (q*a*a+b*b)*(q*c*c+d*d)-(q*a*c+b*d)^2 = q*(a*d-b*c)^2 := by ring

def packet49 (j : Nat) : Int :=
  (if j == 0 then 3099044504245996706400 else 0) +
  ((List.range 49).map fun i =>
    if (i + 1) % 7 == j then 3099044504245996706400 / ((i + 1 : Nat) : Int)
    else 0).sum

def gauss7 (j : Nat) : Int :=
  if j == 0 then 0 else if j == 1 || j == 2 || j == 4 then 1 else -1

def odd49 (j : Nat) : Int := packet49 j - packet49 ((7-j) % 7)
def conv49 (j : Nat) : Int :=
  ((List.range 7).map fun i =>
    let k := (j + 7 - i) % 7
    gauss7 i * (packet49 k + packet49 ((7-k)%7))).sum

def diag49 (j : Nat) : Nat := (7 * odd49 j ^ 2 + conv49 j ^ 2).natAbs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem diag49_gcd : Nat.gcd (diag49 1) (diag49 2) = 4 := by decide +kernel

theorem diag49_no_common_prime (p : Nat) (hp : 4 < p) :
    ¬ (p ∣ diag49 1 ∧ p ∣ diag49 2) := by
  rintro ⟨h1, h2⟩
  have h := Nat.dvd_gcd h1 h2
  rw [diag49_gcd] at h
  exact (Nat.not_le_of_gt hp) (Nat.le_of_dvd (by decide) h)

theorem lcm49_value : (List.range 49).foldl (fun a i => Nat.lcm a (i + 1)) 1 =
    3099044504245996706400 := by decide +kernel

theorem modFourGram : ∀ (u v x y : ZMod 4),
    (u = 1 ∨ u = 3) → (v = 1 ∨ v = 3) →
    (x = 0 ∨ x = 2) → (y = 0 ∨ y = 2) → x+y = 2 →
    3*u*x+v*y = 2 := by decide +kernel

end Yamamura.Research.SafeGaussianProjection
