module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Primality.Lucas
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.TwoDigitLocalSquare

/-- The large Taylor indices already gain strictly more than one wild digit. -/
theorem wild_large_index (p k a j : ℕ) (hp : 1 < p)
    (hk : 1 ≤ k) (hka : k ≤ a) (hj : p^a ≤ j) :
    (p-1) * p^(k-1) < j := by
  calc
    (p-1) * p^(k-1) < p * p^(k-1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ = p^k := by rw [← Nat.pow_succ']; congr; omega
    _ ≤ p^a := Nat.pow_le_pow_right (by omega) hka
    _ ≤ j := hj

/-- Scalar shifts by multiples of p² are immaterial for the second normalized digit. -/
theorem invisible_constant (p x a : ℕ) (ha : 2 ≤ a) :
    (x+p^a) % (p^2)=x % (p^2) := by
  rw [Nat.add_mod, show p^a % (p^2)=0 from Nat.mod_eq_zero_of_dvd (pow_dvd_pow p ha)]
  simp

def polyScale (m : ℕ) (a : Array ℕ) (c : ℕ) : Array ℕ :=
  a.map fun x => (c*x) % m

def polyAdd (m : ℕ) (a b : Array ℕ) : Array ℕ :=
  (List.range a.size).toArray.map fun i => (a[i]!+b[i]!) % m

/-- Coefficient arithmetic modulo the monic polynomial X^d + g(X). -/
def mulX (m : ℕ) (g a : Array ℕ) : Array ℕ :=
  let c := a[g.size-1]!
  (List.range g.size).toArray.map fun i =>
    ((if i=0 then 0 else a[i-1]!) + m - (c*g[i]!)%m) % m

def polyMul (m : ℕ) (g a b : Array ℕ) : Array ℕ :=
  ((List.range g.size).foldl
    (fun (u,v) j => (polyAdd m u (polyScale m v b[j]!),mulX m g v))
    (Array.replicate g.size 0,a)).1

def one (d : ℕ) : Array ℕ := (Array.replicate d 0).set! 0 1

def polyPow (m : ℕ) (g a : Array ℕ) : ℕ → ℕ → Array ℕ
  | 0, _ => one g.size
  | fuel+1, n =>
    let u := polyPow m g a fuel (n/2)
    let v := polyMul m g u u
    if n % 2 == 0 then v else polyMul m g v a

def genuineStep (p order : ℕ) (g z : Array ℕ) : Bool :=
  let one₂ := one g.size
  polyPow (p^2) g z 17 order == one₂ &&
  (polyPow (p^2) g z 8 p).map (· % p) == (Array.replicate g.size 0).set! 1 1

def rowCheck (p b : ℕ) (g step : Array ℕ) : Bool :=
  let M := p^2
  let init := (Array.replicate g.size 0, one g.size, true)
  let res := (List.range ((b+1)*p-1)).foldl
    (fun (A,Z,ok) j =>
      let k := j+1
      let u := polyMul M g Z step
      let c := if k % p == 0 then 1 else p
      let v := if k % p == 0 then k/p else k
      let coef := c*Mathlib.Tactic.Primality.powMod v (p*(p-1)-1) M
      let B := polyAdd M A (polyScale M u coef)
      let test := if k < b*p then true else
        B.any (· != 0) && (polyAdd M B (polyScale M (one g.size) p)).any (· != 0)
      (B,u,ok && test)) init
  res.2.2

set_option maxRecDepth 10000 in
theorem p17_band7 :
    genuineStep 17 9 #[1,4] #[251,237] = true ∧
    rowCheck 17 7 #[1,4] #[251,237] = true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem p17_band11 :
    genuineStep 17 19341 #[1,2,9,10,9,10] #[123,51,127,171,123,80] = true ∧
    rowCheck 17 11 #[1,2,9,10,9,10] #[123,51,127,171,123,80] = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem p17_band12 :
    genuineStep 17 921 #[1,12,6,5,9,2] #[99,75,264,53,127,62] = true ∧
    rowCheck 17 12 #[1,12,6,5,9,2] #[99,75,264,53,127,62] = true := by
  decide +kernel

/-- The concrete strict-Q3 band-84 anchor for the 97-adic odd-valuation branch. -/
theorem p97_band84_anchor :
    9507 ∣ 82397169 ∧ 82397169 % 97 ≠ 0 ∧
    84 * 97^7 ≤ 82397169^2 ∧ 82397169^2 < 85 * 97^7 ∧
    6 * 2^52 ≤ 4*82397169^2 ∧ 4*82397169^2 < 7 * 2^52 := by
  decide +kernel

end Yamamura.Research.TwoDigitLocalSquare
