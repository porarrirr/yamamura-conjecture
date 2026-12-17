module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Common subintervals of the third dyadic quarter and the second band -/

@[expose] public section
namespace Yamamura.Research.DyadicBandPlacement

/-- Stop at the first power above 5/4. This also works for reciprocals of
mantissas just below the next dyadic boundary. -/
private theorem cross {x y : ℕ} (hy : 0 < y) (h : y < x) (hx : 4*x ≤ 5*y) :
    ∃ i : ℕ, 0 < i ∧ 5*y^i ≤ 4*x^i ∧ 16*x^i ≤ 25*y^i := by
  have hq : 0 < (y:ℚ) := by exact_mod_cast hy
  have hh : 1 < (x:ℚ)/y := (one_lt_div hq).mpr (by exact_mod_cast h)
  have hi : (x:ℚ)/y ≤ 5/4 := (div_le_div_iff₀ hq (by norm_num)).mpr (by
    have h₀ : 4*(x:ℚ) ≤ 5*y := by exact_mod_cast hx
    linarith)
  obtain ⟨n,hn,hs⟩ := exists_nat_pow_near (by norm_num : (1:ℚ) ≤ 5/4) hh
  have h₂ : ((x:ℚ)/y)^(n+1) ≤ 25/16 := by
    rw [pow_succ]
    have := mul_le_mul hn hi (by positivity) (by norm_num)
    linarith
  rw [div_pow, div_lt_div_iff₀ (by norm_num) (by positivity)] at hs
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)] at h₂
  refine ⟨n+1,by omega,?_,?_⟩
  · rw [mul_comm _ (4:ℚ)] at hs
    exact_mod_cast hs.le
  rw [mul_comm _ (16:ℚ)] at h₂
  exact_mod_cast h₂

private theorem mantissa {x : ℕ} (ho : Odd x) (hx : 2 ≤ x) :
    ∃ i a : ℕ, 0 < i ∧ 0 < a ∧ 5*2^a ≤ 4*x^i ∧ 5*x^i ≤ 8*2^a := by
  let k := Nat.log 2 x
  have h₁ : 2^k ≤ x := Nat.pow_log_le_self 2 (by omega)
  have h₂ : x < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at h₂; omega
  have h₃ : 2^k < x := by
    have := Nat.odd_iff.mp ho
    have : 2 ∣ (2:ℕ)^k := dvd_pow_self _ (by omega)
    omega
  by_cases hlo : 4*x ≤ 5*2^k
  · obtain ⟨i,hi,hl,hu⟩ := cross (by positivity) h₃ hlo
    refine ⟨i,k*i,hi,Nat.mul_pos hk hi,?_⟩
    rw [pow_mul]; omega
  by_cases hhi : 5*x ≤ 8*2^k
  · exact ⟨1,k,by decide,hk,by rw [pow_one];omega,by rw [pow_one];omega⟩
  have h' : 4*2^(k+1) ≤ 5*x := by rw [pow_succ]; omega
  obtain ⟨i,hi,hl,hu⟩ := cross (by omega) h₂ h'
  let a := (k+1)*i-1
  have ha : 2 ≤ (k+1)*i := by nlinarith
  have he : (2^(k+1))^i = 2^a*2 := by
    rw [← pow_mul, ← pow_succ, show a+1 = (k+1)*i by unfold a; omega]
  rw [he] at hl hu
  exact ⟨i,a,hi,by unfold a; omega,by omega,by omega⟩

/-- Arbitrarily large scales with 5M/2 ≤ p^e ≤ 16M/5, M = 2^k.
Every integer in [13M/2,7M) is then in the second band at p. -/
theorem placement {p : ℕ} (hp : 2 ≤ p) (ho : Odd p) (T : ℕ) :
    ∃ k e : ℕ, T < 2^k ∧ 0 < e ∧ 5*2^k ≤ 2*p^e ∧ 5*p^e ≤ 16*2^k := by
  obtain ⟨v,hv⟩ := pow_unbounded_of_one_lt (4*T+2) (show 1 < p by omega)
  have hv0 : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega, pow_zero] at hv; omega
  obtain ⟨i,a,hi,ha,hl,hu⟩ := mantissa (x := p^v) ho.pow (by omega)
  have hle := Nat.pow_le_pow_right (show 0 < p^v by omega) (show 1 ≤ i by omega)
  rw [pow_one] at hle
  have he : 2^a = 2^(a-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [he] at hl hu
  refine ⟨a-1,v*i,by omega,Nat.mul_pos hv0 hi,?_⟩
  rw [pow_mul]; omega


private theorem gap {x V M : ℕ} (h : 2*x^2 ≤ 13*M) (hv : 10000*V^2 < M) :
    (x+V)^2 < 7*M := by
  have h' : 2*(x:ℤ)^2 ≤ 13*M := by exact_mod_cast h
  have hv' : 10000*(V:ℤ)^2 < M := by exact_mod_cast hv
  have hh : ((x:ℤ)+V)^2 < 7*M := by nlinarith [sq_nonneg ((x:ℤ)-20*V)]
  exact_mod_cast hh

/-- Fit an arithmetic progression of blocks into one prescribed scale. -/
theorem fit {W k : ℕ} (hp' : 0 < W) (B H T : ℕ)
    (hk : 10000*(W+H*W+B)^2+T^2 < 2^k) :
    ∃ a : ℕ, T < a*W ∧ ∀ j ≤ H, ∀ b ≤ B, let m := (a+j)*W+b
      13*2^k ≤ 2*m^2 ∧ m^2 < 7*2^k := by
  let V := W+H*W+B
  change 10000*V^2+T^2 < 2^k at hk
  let y := 13*2^k/2
  let x := Nat.sqrt y
  let a := x/W+1
  have hx : x < a*W := by
    rw [← Nat.div_lt_iff_lt_mul hp']
    exact Nat.lt_succ_self _
  have ha : a*W ≤ x+W := by
    unfold a
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hT : T ≤ x := Nat.le_sqrt'.mpr (by unfold y; omega)
  have hL : 13*2^k < 2*(x+1)^2 := by
    have hh : 13*2^k/2 < (x+1)^2 := Nat.lt_succ_sqrt' y
    omega
  have hU : (x+V)^2 < 7*2^k :=
    gap (by have hh : x^2 ≤ 13*2^k/2 := Nat.sqrt_le' y; omega) (by omega)
  refine ⟨a,hT.trans_lt hx,fun j hj b hb ↦ ?_⟩
  dsimp only
  rw [add_mul]
  have l := Nat.pow_le_pow_left (show x+1 ≤ a*W+j*W+b by omega) 2
  have u := Nat.pow_le_pow_left (show a*W+j*W+b ≤ x+V by
    have := Nat.mul_le_mul_right W hj
    unfold V; omega) 2
  omega

/-- Any number of consecutive blocks with step p−1 fits in a single
common band, beginning beyond a specified lower bound on the root. -/
theorem blocks {p : ℕ} (hp : 2 ≤ p) (ho : Odd p) (B H T : ℕ) :
    ∃ a k e : ℕ, T < a*(p-1) ∧ 0 < e ∧
      ∀ j ≤ H, ∀ b ≤ B, let m := (a+j)*(p-1)+b
        6*2^k ≤ m^2 ∧ m^2 < 7*2^k ∧ 2*p^e ≤ m^2 ∧ m^2 < 3*p^e := by
  let V := p-1+H*(p-1)+B
  obtain ⟨k,e,hk,he,hl,hu⟩ := placement hp ho (10000*V^2+T^2)
  obtain ⟨a,ha,h⟩ := fit (by omega : 0 < p-1) B H T hk
  refine ⟨a,k,e,ha,he,fun j hj b hb ↦ ?_⟩
  obtain ⟨l,u⟩ := h j hj b hb
  dsimp only
  omega

end Yamamura.Research.DyadicBandPlacement
