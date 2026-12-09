module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Parity

/-!
# Integer certificates for the third 11-adic trace band

The separate argument in the research note identifies these modular
integers with the actual trace valuations. The fourth-depth replay is
also provided independently in Python.
-/

public section

namespace Yamamura.ElevenTwoTraceBand

/-- Successive squaring with more than enough fuel for the fixed moduli. -/
def powStep (m b e a : ℕ) : ℕ → ℕ
  | 0 => a
  | fuel + 1 =>
    if e = 0 then a
    else powStep m (b * b % m) (e / 2)
      (if e % 2 = 1 then a * b % m else a) fuel

def powMod (m b e : ℕ) : ℕ := powStep m b e 1 16

/-- Split off at most two powers of 11; all indices are below 1331. -/
def coefficient3 (j : ℕ) : ℕ :=
  if j % 121 = 0 then powMod 1331 (j / 121) 1209
  else if j % 11 = 0 then 11 * powMod 1331 (j / 11) 1209 % 1331
  else 121 * powMod 1331 j 1209 % 1331

def localV3 (x : ℕ) : ℕ :=
  if x = 0 then 3 else if x % 121 = 0 then 2
  else if x % 11 = 0 then 1 else 0

def hit (c : ℕ) : Bool :=
  (1155 ≤ c && c ≤ 1165 && c ≠ 1159) ||
  (1199 ≤ c && c ≤ 1209 && c ≠ 1203)

def profile : List (ℕ × ℕ × ℕ) :=
  (((List.range 1209).foldl
    (fun (st : ℕ × ℕ × List (ℕ × ℕ × ℕ)) k =>
      let j := k + 1
      let c := coefficient3 j
      let u := (st.1 + c * powMod 1331 124 (j % 5)) % 1331
      let v := (st.2.1 + c * powMod 1331 735 (j % 5)) % 1331
      (u, v, if 1089 ≤ j then (j, localV3 u, localV3 v) :: st.2.2 else st.2.2))
    (0, 0, [])).2.2).reverse

def expected : List (ℕ × ℕ × ℕ) :=
  (List.range 121).map (fun i =>
    let c := i + 1089
    (c, 1, if hit c then 2 else if c = 1159 || c = 1203 then 3 else 1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem profile_checked : profile = expected := by
  decide

theorem marked_roots (r : Fin 2) :
    (if r.val = 0 then 124 else 735) ^ 5 % 1331 = 1 := by
  decide +revert

theorem binary_band_at_115 : 6 * 8192 ≤ 4 * (115 ^ 2) ∧
    4 * (115 ^ 2) < 7 * 8192 ∧ (115 ^ 2) / 11 = 1202 := by
  norm_num

def sixthFactor {R : Type*} [CommRing R] (x : R) : R :=
  (4 : R) + (5 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (10 : R) * x ^ 4 + (9 : R) * x ^ 5 + (1 : R) * x ^ 6

def ninthLog {R : Type*} [CommRing R] (x : R) : R :=
  (1 : R) * x ^ 1 + (6 : R) * x ^ 2 + (4 : R) * x ^ 3 + (3 : R) * x ^ 4 + (9 : R) * x ^ 5 + (2 : R) * x ^ 6 + (8 : R) * x ^ 7 + (7 : R) * x ^ 8 + (5 : R) * x ^ 9

theorem ninthLog_factorization {R : Type*} [CommRing R] [CharP R 11] (x : R) :
    ninthLog x = 5 * x * (x + 2) * (x + 8) * sixthFactor x := by
  have hc : (11 : R) = 0 := CharP.cast_eq_zero R 11
  unfold ninthLog sixthFactor
  have h : (1 : R) * x ^ 1 + (6 : R) * x ^ 2 + (4 : R) * x ^ 3 + (3 : R) * x ^ 4 + (9 : R) * x ^ 5 + (2 : R) * x ^ 6 + (8 : R) * x ^ 7 + (7 : R) * x ^ 8 + (5 : R) * x ^ 9 =
      5 * x * (x + 2) * (x + 8) * ((4 : R) + (5 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (10 : R) * x ^ 4 + (9 : R) * x ^ 5 + (1 : R) * x ^ 6) + 11 * ((-29 : R) * x ^ 1 + (-54 : R) * x ^ 2 + (-46 : R) * x ^ 3 + (-52 : R) * x ^ 4 + (-96 : R) * x ^ 5 + (-113 : R) * x ^ 6 + (-52 : R) * x ^ 7 + (-8 : R) * x ^ 8) := by ring
  simpa only [hc, zero_mul, add_zero] using h

theorem sixthFactor_even_order {R : Type*} [CommRing R] [CharP R 11] (x : R)
    (hx : sixthFactor x = 0) : x ^ 442890 = -1 := by
  have hc : (11 : R) = 0 := CharP.cast_eq_zero R 11
  have h0 : x ^ 0 = (1 : R) := by simp
  have h1 : x ^ 1 = (1 : R) * x ^ 1 := by
    calc
      x ^ 1 = (x ^ 0) ^ 2 * x ^ 1 := by rw [← pow_mul, ← pow_add]
      _ = ((1 : R)) ^ 2 * x ^ 1 := congrArg (fun t : R => t ^ 2 * x ^ 1) h0
      _ = ((1 : R) * x ^ 1) + sixthFactor x * (0) + 11 * (0) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h2 : x ^ 3 = (1 : R) * x ^ 3 := by
    calc
      x ^ 3 = (x ^ 1) ^ 2 * x ^ 1 := by rw [← pow_mul, ← pow_add]
      _ = ((1 : R) * x ^ 1) ^ 2 * x ^ 1 := congrArg (fun t : R => t ^ 2 * x ^ 1) h1
      _ = ((1 : R) * x ^ 3) + sixthFactor x * (0) + 11 * (0) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h3 : x ^ 6 = (7 : R) + (6 : R) * x ^ 1 + (8 : R) * x ^ 2 + (6 : R) * x ^ 3 + (1 : R) * x ^ 4 + (2 : R) * x ^ 5 := by
    calc
      x ^ 6 = (x ^ 3) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((1 : R) * x ^ 3) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h2
      _ = ((7 : R) + (6 : R) * x ^ 1 + (8 : R) * x ^ 2 + (6 : R) * x ^ 3 + (1 : R) * x ^ 4 + (2 : R) * x ^ 5) + sixthFactor x * ((1 : R)) + 11 * ((-1 : R) + (-1 : R) * x ^ 1 + (-1 : R) * x ^ 2 + (-1 : R) * x ^ 3 + (-1 : R) * x ^ 4 + (-1 : R) * x ^ 5) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h4 : x ^ 13 = (7 : R) + (8 : R) * x ^ 2 + (2 : R) * x ^ 3 + (3 : R) * x ^ 4 + (10 : R) * x ^ 5 := by
    calc
      x ^ 13 = (x ^ 6) ^ 2 * x ^ 1 := by rw [← pow_mul, ← pow_add]
      _ = ((7 : R) + (6 : R) * x ^ 1 + (8 : R) * x ^ 2 + (6 : R) * x ^ 3 + (1 : R) * x ^ 4 + (2 : R) * x ^ 5) ^ 2 * x ^ 1 := congrArg (fun t : R => t ^ 2 * x ^ 1) h3
      _ = ((7 : R) + (8 : R) * x ^ 2 + (2 : R) * x ^ 3 + (3 : R) * x ^ 4 + (10 : R) * x ^ 5) + sixthFactor x * ((1 : R) + (10 : R) * x ^ 2 + (9 : R) * x ^ 3 + (1 : R) * x ^ 4 + (4 : R) * x ^ 5) + 11 * ((-1 : R) + (4 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (8 : R) * x ^ 4 + (3 : R) * x ^ 5 + (-3 : R) * x ^ 6 + (-11 : R) * x ^ 7 + (-7 : R) * x ^ 8 + (-3 : R) * x ^ 9 + (-3 : R) * x ^ 10) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h5 : x ^ 27 = (5 : R) + (3 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (2 : R) * x ^ 4 + (7 : R) * x ^ 5 := by
    calc
      x ^ 27 = (x ^ 13) ^ 2 * x ^ 1 := by rw [← pow_mul, ← pow_add]
      _ = ((7 : R) + (8 : R) * x ^ 2 + (2 : R) * x ^ 3 + (3 : R) * x ^ 4 + (10 : R) * x ^ 5) ^ 2 * x ^ 1 := congrArg (fun t : R => t ^ 2 * x ^ 1) h4
      _ = ((5 : R) + (3 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (2 : R) * x ^ 4 + (7 : R) * x ^ 5) + sixthFactor x * ((7 : R) + (5 : R) * x ^ 2 + (9 : R) * x ^ 3 + (7 : R) * x ^ 4 + (1 : R) * x ^ 5) + 11 * ((-3 : R) + (1 : R) * x ^ 1 + (-4 : R) * x ^ 2 + (1 : R) * x ^ 3 + (-12 : R) * x ^ 4 + (-5 : R) * x ^ 5 + (4 : R) * x ^ 6 + (-11 : R) * x ^ 7 + (1 : R) * x ^ 8 + (-3 : R) * x ^ 9 + (4 : R) * x ^ 10 + (9 : R) * x ^ 11) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h6 : x ^ 54 = (8 : R) + (6 : R) * x ^ 1 + (3 : R) * x ^ 2 + (8 : R) * x ^ 3 + (7 : R) * x ^ 4 + (4 : R) * x ^ 5 := by
    calc
      x ^ 54 = (x ^ 27) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((5 : R) + (3 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (2 : R) * x ^ 4 + (7 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h5
      _ = ((8 : R) + (6 : R) * x ^ 1 + (3 : R) * x ^ 2 + (8 : R) * x ^ 3 + (7 : R) * x ^ 4 + (4 : R) * x ^ 5) + sixthFactor x * ((7 : R) + (1 : R) * x ^ 2 + (5 : R) * x ^ 3 + (5 : R) * x ^ 4) + 11 * ((-1 : R) + (-1 : R) * x ^ 1 + (1 : R) * x ^ 2 + (-6 : R) * x ^ 4 + (2 : R) * x ^ 6 + (-2 : R) * x ^ 7 + (-2 : R) * x ^ 8 + (-2 : R) * x ^ 9 + (4 : R) * x ^ 10) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h7 : x ^ 108 = (3 : R) * x ^ 1 + (7 : R) * x ^ 2 + (4 : R) * x ^ 3 + (5 : R) * x ^ 4 + (4 : R) * x ^ 5 := by
    calc
      x ^ 108 = (x ^ 54) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((8 : R) + (6 : R) * x ^ 1 + (3 : R) * x ^ 2 + (8 : R) * x ^ 3 + (7 : R) * x ^ 4 + (4 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h6
      _ = ((3 : R) * x ^ 1 + (7 : R) * x ^ 2 + (4 : R) * x ^ 3 + (5 : R) * x ^ 4 + (4 : R) * x ^ 5) + sixthFactor x * ((5 : R) + (6 : R) * x ^ 1 + (8 : R) * x ^ 2 + (5 : R) * x ^ 4) + 11 * ((4 : R) + (4 : R) * x ^ 1 + (7 : R) * x ^ 3 + (8 : R) * x ^ 4 + (2 : R) * x ^ 5 + (3 : R) * x ^ 7 + (5 : R) * x ^ 8 + (1 : R) * x ^ 9 + (1 : R) * x ^ 10) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h8 : x ^ 216 = (9 : R) + (5 : R) * x ^ 1 + (10 : R) * x ^ 3 + (2 : R) * x ^ 4 + (9 : R) * x ^ 5 := by
    calc
      x ^ 216 = (x ^ 108) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((3 : R) * x ^ 1 + (7 : R) * x ^ 2 + (4 : R) * x ^ 3 + (5 : R) * x ^ 4 + (4 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h7
      _ = ((9 : R) + (5 : R) * x ^ 1 + (10 : R) * x ^ 3 + (2 : R) * x ^ 4 + (9 : R) * x ^ 5) + sixthFactor x * ((6 : R) + (5 : R) * x ^ 1 + (8 : R) * x ^ 2 + (6 : R) * x ^ 3 + (5 : R) * x ^ 4) + 11 * ((-3 : R) + (-5 : R) * x ^ 1 + (-6 : R) * x ^ 2 + (-7 : R) * x ^ 3 + (-8 : R) * x ^ 4 + (-10 : R) * x ^ 5 + (-6 : R) * x ^ 6 + (-6 : R) * x ^ 7 + (-5 : R) * x ^ 8 + (-1 : R) * x ^ 9 + (1 : R) * x ^ 10) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h9 : x ^ 432 = (3 : R) + (9 : R) * x ^ 1 + (1 : R) * x ^ 2 + (6 : R) * x ^ 3 + (10 : R) * x ^ 4 + (9 : R) * x ^ 5 := by
    calc
      x ^ 432 = (x ^ 216) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((9 : R) + (5 : R) * x ^ 1 + (10 : R) * x ^ 3 + (2 : R) * x ^ 4 + (9 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h8
      _ = ((3 : R) + (9 : R) * x ^ 1 + (1 : R) * x ^ 2 + (6 : R) * x ^ 3 + (10 : R) * x ^ 4 + (9 : R) * x ^ 5) + sixthFactor x * ((3 : R) + (1 : R) * x ^ 2 + (4 : R) * x ^ 4) + 11 * ((6 : R) + (6 : R) * x ^ 1 + (1 : R) * x ^ 2 + (14 : R) * x ^ 3 + (7 : R) * x ^ 4 + (11 : R) * x ^ 5 + (15 : R) * x ^ 6 + (1 : R) * x ^ 7 + (13 : R) * x ^ 8 + (7 : R) * x ^ 10) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h10 : x ^ 865 = (7 : R) + (7 : R) * x ^ 1 + (9 : R) * x ^ 2 + (5 : R) * x ^ 3 + (3 : R) * x ^ 4 + (9 : R) * x ^ 5 := by
    calc
      x ^ 865 = (x ^ 432) ^ 2 * x ^ 1 := by rw [← pow_mul, ← pow_add]
      _ = ((3 : R) + (9 : R) * x ^ 1 + (1 : R) * x ^ 2 + (6 : R) * x ^ 3 + (10 : R) * x ^ 4 + (9 : R) * x ^ 5) ^ 2 * x ^ 1 := congrArg (fun t : R => t ^ 2 * x ^ 1) h9
      _ = ((7 : R) + (7 : R) * x ^ 1 + (9 : R) * x ^ 2 + (5 : R) * x ^ 3 + (3 : R) * x ^ 4 + (9 : R) * x ^ 5) + sixthFactor x * ((1 : R) + (2 : R) * x ^ 1 + (8 : R) * x ^ 2 + (5 : R) * x ^ 3 + (1 : R) * x ^ 4 + (4 : R) * x ^ 5) + 11 * ((-1 : R) + (-1 : R) * x ^ 1 + (1 : R) * x ^ 3 + (-2 : R) * x ^ 4 + (5 : R) * x ^ 5 + (9 : R) * x ^ 6 + (7 : R) * x ^ 7 + (5 : R) * x ^ 8 + (14 : R) * x ^ 9 + (13 : R) * x ^ 10 + (7 : R) * x ^ 11) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h11 : x ^ 1730 = (1 : R) + (3 : R) * x ^ 1 + (4 : R) * x ^ 2 + (4 : R) * x ^ 4 + (3 : R) * x ^ 5 := by
    calc
      x ^ 1730 = (x ^ 865) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((7 : R) + (7 : R) * x ^ 1 + (9 : R) * x ^ 2 + (5 : R) * x ^ 3 + (3 : R) * x ^ 4 + (9 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h10
      _ = ((1 : R) + (3 : R) * x ^ 1 + (4 : R) * x ^ 2 + (4 : R) * x ^ 4 + (3 : R) * x ^ 5) + sixthFactor x * ((1 : R) + (6 : R) * x ^ 1 + (7 : R) * x ^ 2 + (7 : R) * x ^ 3 + (4 : R) * x ^ 4) + 11 * ((4 : R) + (6 : R) * x ^ 1 + (10 : R) * x ^ 2 + (10 : R) * x ^ 3 + (7 : R) * x ^ 4 + (10 : R) * x ^ 5 + (3 : R) * x ^ 6 + (3 : R) * x ^ 7 + (-1 : R) * x ^ 8 + (1 : R) * x ^ 9 + (7 : R) * x ^ 10) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h12 : x ^ 3460 = (7 : R) + (9 : R) * x ^ 1 + (2 : R) * x ^ 2 + (4 : R) * x ^ 3 + (9 : R) * x ^ 4 + (1 : R) * x ^ 5 := by
    calc
      x ^ 3460 = (x ^ 1730) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((1 : R) + (3 : R) * x ^ 1 + (4 : R) * x ^ 2 + (4 : R) * x ^ 4 + (3 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h11
      _ = ((7 : R) + (9 : R) * x ^ 1 + (2 : R) * x ^ 2 + (4 : R) * x ^ 3 + (9 : R) * x ^ 4 + (1 : R) * x ^ 5) + sixthFactor x * ((4 : R) + (8 : R) * x ^ 1 + (10 : R) * x ^ 2 + (9 : R) * x ^ 3 + (9 : R) * x ^ 4) + 11 * ((-2 : R) + (-5 : R) * x ^ 1 + (-7 : R) * x ^ 2 + (-10 : R) * x ^ 3 + (-16 : R) * x ^ 4 + (-19 : R) * x ^ 5 + (-18 : R) * x ^ 6 + (-19 : R) * x ^ 7 + (-15 : R) * x ^ 8 + (-6 : R) * x ^ 9) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h13 : x ^ 6920 = (10 : R) + (7 : R) * x ^ 1 + (2 : R) * x ^ 2 + (1 : R) * x ^ 3 + (6 : R) * x ^ 4 + (7 : R) * x ^ 5 := by
    calc
      x ^ 6920 = (x ^ 3460) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((7 : R) + (9 : R) * x ^ 1 + (2 : R) * x ^ 2 + (4 : R) * x ^ 3 + (9 : R) * x ^ 4 + (1 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h12
      _ = ((10 : R) + (7 : R) * x ^ 1 + (2 : R) * x ^ 2 + (1 : R) * x ^ 3 + (6 : R) * x ^ 4 + (7 : R) * x ^ 5) + sixthFactor x * ((7 : R) + (10 : R) * x ^ 1 + (9 : R) * x ^ 2 + (9 : R) * x ^ 3 + (1 : R) * x ^ 4) + 11 * ((1 : R) + (4 : R) * x ^ 1 + (-5 : R) * x ^ 3 + (-5 : R) * x ^ 5 + (-15 : R) * x ^ 6 + (-10 : R) * x ^ 7 + (-1 : R) * x ^ 8) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h14 : x ^ 13840 = (7 : R) + (6 : R) * x ^ 1 + (2 : R) * x ^ 2 + (7 : R) * x ^ 3 + (7 : R) * x ^ 4 + (2 : R) * x ^ 5 := by
    calc
      x ^ 13840 = (x ^ 6920) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((10 : R) + (7 : R) * x ^ 1 + (2 : R) * x ^ 2 + (1 : R) * x ^ 3 + (6 : R) * x ^ 4 + (7 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h13
      _ = ((7 : R) + (6 : R) * x ^ 1 + (2 : R) * x ^ 2 + (7 : R) * x ^ 3 + (7 : R) * x ^ 4 + (2 : R) * x ^ 5) + sixthFactor x * ((4 : R) + (1 : R) * x ^ 1 + (1 : R) * x ^ 2 + (6 : R) * x ^ 3 + (5 : R) * x ^ 4) + 11 * ((7 : R) + (10 : R) * x ^ 1 + (6 : R) * x ^ 2 + (-1 : R) * x ^ 3 + (3 : R) * x ^ 4 + (12 : R) * x ^ 5 + (5 : R) * x ^ 6 + (-5 : R) * x ^ 7 + (-5 : R) * x ^ 8 + (3 : R) * x ^ 9 + (4 : R) * x ^ 10) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h15 : x ^ 27680 = (7 : R) + (8 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (3 : R) * x ^ 4 + (4 : R) * x ^ 5 := by
    calc
      x ^ 27680 = (x ^ 13840) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((7 : R) + (6 : R) * x ^ 1 + (2 : R) * x ^ 2 + (7 : R) * x ^ 3 + (7 : R) * x ^ 4 + (2 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h14
      _ = ((7 : R) + (8 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (3 : R) * x ^ 4 + (4 : R) * x ^ 5) + sixthFactor x * ((5 : R) + (10 : R) * x ^ 1 + (10 : R) * x ^ 2 + (3 : R) * x ^ 3 + (4 : R) * x ^ 4) + 11 * ((2 : R) + (1 : R) * x ^ 1 + (-4 : R) * x ^ 2 + (2 : R) * x ^ 4 + (-8 : R) * x ^ 5 + (-11 : R) * x ^ 6 + (-4 : R) * x ^ 7 + (-1 : R) * x ^ 9) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h16 : x ^ 55361 = (1 : R) + (6 : R) * x ^ 1 + (3 : R) * x ^ 2 + (7 : R) * x ^ 3 + (9 : R) * x ^ 4 + (1 : R) * x ^ 5 := by
    calc
      x ^ 55361 = (x ^ 27680) ^ 2 * x ^ 1 := by rw [← pow_mul, ← pow_add]
      _ = ((7 : R) + (8 : R) * x ^ 1 + (3 : R) * x ^ 2 + (5 : R) * x ^ 3 + (3 : R) * x ^ 4 + (4 : R) * x ^ 5) ^ 2 * x ^ 1 := congrArg (fun t : R => t ^ 2 * x ^ 1) h15
      _ = ((1 : R) + (6 : R) * x ^ 1 + (3 : R) * x ^ 2 + (7 : R) * x ^ 3 + (9 : R) * x ^ 4 + (1 : R) * x ^ 5) + sixthFactor x * ((8 : R) + (9 : R) * x ^ 1 + (10 : R) * x ^ 2 + (1 : R) * x ^ 3 + (1 : R) * x ^ 4 + (5 : R) * x ^ 5) + 11 * ((-3 : R) + (-3 : R) * x ^ 1 + (-2 : R) * x ^ 3 + (-5 : R) * x ^ 4 + (-10 : R) * x ^ 5 + (-8 : R) * x ^ 6 + (-2 : R) * x ^ 7 + (-1 : R) * x ^ 9 + (-2 : R) * x ^ 10 + (1 : R) * x ^ 11) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h17 : x ^ 110722 = (6 : R) + (6 : R) * x ^ 1 + (8 : R) * x ^ 4 + (5 : R) * x ^ 5 := by
    calc
      x ^ 110722 = (x ^ 55361) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((1 : R) + (6 : R) * x ^ 1 + (3 : R) * x ^ 2 + (7 : R) * x ^ 3 + (9 : R) * x ^ 4 + (1 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h16
      _ = ((6 : R) + (6 : R) * x ^ 1 + (8 : R) * x ^ 4 + (5 : R) * x ^ 5) + sixthFactor x * ((7 : R) + (1 : R) * x ^ 1 + (4 : R) * x ^ 2 + (9 : R) * x ^ 3 + (1 : R) * x ^ 4) + 11 * ((-3 : R) + (-3 : R) * x ^ 1 + (-4 : R) * x ^ 3 + (-3 : R) * x ^ 4 + (2 : R) * x ^ 5 + (1 : R) * x ^ 6) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h18 : x ^ 221445 = (8 : R) + (9 : R) * x ^ 1 + (5 : R) * x ^ 3 + (8 : R) * x ^ 4 + (6 : R) * x ^ 5 := by
    calc
      x ^ 221445 = (x ^ 110722) ^ 2 * x ^ 1 := by rw [← pow_mul, ← pow_add]
      _ = ((6 : R) + (6 : R) * x ^ 1 + (8 : R) * x ^ 4 + (5 : R) * x ^ 5) ^ 2 * x ^ 1 := congrArg (fun t : R => t ^ 2 * x ^ 1) h17
      _ = ((8 : R) + (9 : R) * x ^ 1 + (5 : R) * x ^ 3 + (8 : R) * x ^ 4 + (6 : R) * x ^ 5) + sixthFactor x * ((9 : R) + (1 : R) * x ^ 1 + (10 : R) * x ^ 2 + (8 : R) * x ^ 3 + (9 : R) * x ^ 4 + (3 : R) * x ^ 5) + 11 * ((-4 : R) + (-2 : R) * x ^ 1 + (-9 : R) * x ^ 3 + (-19 : R) * x ^ 4 + (-12 : R) * x ^ 5 + (-4 : R) * x ^ 6 + (-15 : R) * x ^ 7 + (-17 : R) * x ^ 8 + (-5 : R) * x ^ 9 + (4 : R) * x ^ 10 + (2 : R) * x ^ 11) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h19 : x ^ 442890 = (10 : R) := by
    calc
      x ^ 442890 = (x ^ 221445) ^ 2 * x ^ 0 := by rw [← pow_mul, ← pow_add]
      _ = ((8 : R) + (9 : R) * x ^ 1 + (5 : R) * x ^ 3 + (8 : R) * x ^ 4 + (6 : R) * x ^ 5) ^ 2 * x ^ 0 := congrArg (fun t : R => t ^ 2 * x ^ 0) h18
      _ = ((10 : R)) + sixthFactor x * ((8 : R) + (4 : R) * x ^ 1 + (1 : R) * x ^ 2 + (3 : R) * x ^ 3 + (3 : R) * x ^ 4) + 11 * ((2 : R) + (8 : R) * x ^ 1 + (3 : R) * x ^ 2 + (1 : R) * x ^ 3 + (8 : R) * x ^ 4 + (9 : R) * x ^ 5 + (5 : R) * x ^ 6 + (2 : R) * x ^ 7 + (6 : R) * x ^ 8 + (6 : R) * x ^ 9 + (3 : R) * x ^ 10) := by
        unfold sixthFactor
        ring
      _ = _ := by simp [hx, hc]
  have h11 : (10 : R) = -1 := by
    calc
      (10 : R) = 11 - 1 := by ring
      _ = -1 := by rw [hc, zero_sub]
  rw [← h11]
  exact h19

/-- In any characteristic-11 field, the sixth factor contributes no
root of odd order, without an irreducibility requirement. -/
theorem sixthFactor_no_odd_torsion {R : Type*} [Field R] [CharP R 11]
    {x : R} {n : ℕ} (hx : sixthFactor x = 0) (hn : Odd n)
    (hxn : x ^ n = 1) : False := by
  have e : (-1 : R) ^ n = 1 := calc
    (-1 : R) ^ n = (x ^ 442890) ^ n := by rw [sixthFactor_even_order x hx]
    _ = (x ^ n) ^ 442890 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = 1 := by rw [hxn, one_pow]
  have : Fact (2 < 11) := ⟨by decide⟩
  exact CharP.neg_one_ne_one R 11 (by simpa only [hn.neg_one_pow] using e)

/-- The two marked points exhaust the odd-order zero set of the leading log. -/
theorem ninthLog_odd_torsion_roots {R : Type*} [Field R] [CharP R 11]
    {x : R} {n : ℕ} (hn : Odd n) (hxn : x ^ n = 1) (hr : ninthLog x = 0) :
    x = 3 ∨ x = 9 := by
  have hc : (11 : R) = 0 := CharP.cast_eq_zero R 11
  have h5 : (5 : R) ≠ 0 := by
    intro H
    exact (by decide : ¬11 ∣ 5) ((CharP.cast_eq_zero_iff R 11 5).1 H)
  have hx : x ≠ 0 := by
    intro H
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact (by decide : ¬ Odd (0 : ℕ)) hn
    rw [H, zero_pow hn0] at hxn
    exact zero_ne_one hxn
  rw [ninthLog_factorization] at hr
  have h' := (mul_eq_zero.mp hr)
  rcases h' with h' | hg
  · rcases mul_eq_zero.mp h' with h' | h8
    · rcases mul_eq_zero.mp h' with h' | h2
      · exact ((mul_ne_zero h5 hx) h').elim
      · right
        calc
          x = (x + 2) - 2 := by ring
          _ = 9 - 11 := by rw [h2]; ring
          _ = 9 := by rw [hc, sub_zero]
    · left
      calc
        x = (x + 8) - 8 := by ring
        _ = 3 - 11 := by rw [h8]; ring
        _ = 3 := by rw [hc, sub_zero]
  · exact (sixthFactor_no_odd_torsion hg hn hxn).elim

theorem marked_odd_roots {R : Type*} [CommRing R] [CharP R 11] :
    ninthLog (3 : R) = 0 ∧ ninthLog (9 : R) = 0 ∧
    (3 : R) ^ 5 = 1 ∧ (9 : R) ^ 5 = 1 := by
  have hc : (11 : R) = 0 := CharP.cast_eq_zero R 11
  have h3 : (3 : R) + 8 = 11 := by ring
  have h9 : (9 : R) + 2 = 11 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ninthLog_factorization, h3, hc, mul_zero, zero_mul]
  · rw [ninthLog_factorization, h9, hc, mul_zero, zero_mul, zero_mul]
  · calc
      (3 : R) ^ 5 = 1 + 22 * 11 := by ring
      _ = 1 := by rw [hc, mul_zero, add_zero]
  · calc
      (9 : R) ^ 5 = 1 + 5368 * 11 := by ring
      _ = 1 := by rw [hc, mul_zero, add_zero]

end Yamamura.ElevenTwoTraceBand
