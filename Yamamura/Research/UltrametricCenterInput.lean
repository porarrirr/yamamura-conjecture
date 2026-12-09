module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.UltrametricCenterInput

/-- Ultrametric transitivity at finite depth: depth-`k` congruence through a
center `b` gives depth-`k` congruence of the endpoints, the nearest-center
ultrametric input. -/
public theorem dvd_sub_trans {q : ℕ} {k : ℕ} {a b c : ℤ}
    (hab : (q : ℤ) ^ k ∣ a - b) (hbc : (q : ℤ) ^ k ∣ b - c) :
    (q : ℤ) ^ k ∣ a - c := by
  have h : a - c = (a - b) + (b - c) := by ring
  rw [h]
  exact dvd_add hab hbc

/-- Ultrametric strictness: if the center-to-`c` leg fails depth `k` while the
`a`-to-center leg holds, then the endpoint leg must also fail depth `k`. -/
public theorem not_dvd_sub_of_left_dvd {q : ℕ} {k : ℕ} {a b c : ℤ}
    (hab : (q : ℤ) ^ k ∣ a - b) (hbc : ¬ (q : ℤ) ^ k ∣ b - c) :
    ¬ (q : ℤ) ^ k ∣ a - c := by
  intro hac
  have h : b - c = (a - c) - (a - b) := by ring
  rw [h] at hbc
  exact hbc (dvd_sub hac hab)

/-- Symmetric form: failure on the left leg propagates to the endpoints. -/
public theorem not_dvd_sub_of_right_dvd {q : ℕ} {k : ℕ} {a b c : ℤ}
    (hab : ¬ (q : ℤ) ^ k ∣ a - b) (hbc : (q : ℤ) ^ k ∣ b - c) :
    ¬ (q : ℤ) ^ k ∣ a - c := by
  intro hac
  have h : a - b = (a - c) - (b - c) := by ring
  rw [h] at hab
  exact hab (dvd_sub hac hbc)

/-- Frobenius-fixed residue descent input: every `ZMod p` element is fixed by
Frobenius, the base layer of the fixed-residue descent. -/
public theorem frobenius_fixed_zmod (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    x ^ p = x :=
  ZMod.pow_card x

/-- Frobenius congruence descent: `(x − y)^p ≡ x^p − y^p` in characteristic
`p`, so Frobenius preserves residue differences exactly. -/
public theorem frobenius_sub {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (x y : R) :
    (x - y) ^ p = x ^ p - y ^ p :=
  sub_pow_char x y

end Yamamura.Research.UltrametricCenterInput
