module
public import Yamamura.Research.NearFourthThirdBand
import Mathlib.Tactic.Primality.Lucas

@[expose] public section

namespace Yamamura.Research.NearFourthThirdBand

open Mathlib.Tactic.Primality
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

/-- Fuel keeps kernel evaluation structural and avoids the large logical
well-founded recursion in the imported powering function. -/
def fastPow (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%p
  | f+1, e => if e=0 then 1%p else
      let z := fastPow a p f (e/2)
      if e%2=1 then (z*z*a)%p else (z*z)%p

theorem fastPow_cast (a p f e : ℕ) (he : e<2^f) :
    (fastPow a p f e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero =>
    have hz : e=0 := by simpa using he
    subst e
    simp [fastPow, ZMod.natCast_mod]
  | succ f ih =>
    by_cases hz : e=0
    · simp [hz,fastPow,ZMod.natCast_mod]
    have hlt : e/2 < 2^f := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).2
      simpa only [pow_succ] using he
    rw [fastPow,ite_eq_right hz]
    by_cases hb : e%2=1
    · rw [ite_eq_left hb,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ hlt,←pow_add,←pow_succ]
      congr 1
      omega
    · rw [ite_eq_right hb,ZMod.natCast_mod,Nat.cast_mul,ih _ hlt,←pow_add]
      congr 1
      omega

private theorem fastPow_lt (a p f e : ℕ) (hp : 0<p) : fastPow a p f e < p := by
  cases f with
  | zero => exact Nat.mod_lt _ hp
  | succ f =>
    unfold fastPow
    split <;> (first | exact Nat.mod_lt _ hp | split <;> exact Nat.mod_lt _ hp)

theorem powMod_fast (a e p : ℕ) (hp : 0<p) (he : e<2^160) :
    powMod a e p = fastPow a p 160 e := by
  rw [powMod_def, ← ZMod.val_natCast, Nat.cast_pow, ← fastPow_cast a p 160 e he,
    ZMod.val_natCast, Nat.mod_eq_of_lt (fastPow_lt a p 160 e hp)]

private theorem neg_character_of_powMod {p : ℕ} [Fact p.Prime] (hp : 3<p)
    (a : ℤ) (b : ℕ) (hab : (a : ZMod p) = (b : ZMod p))
    (he : powMod b (p/2) p = p-1) : legendreSym p a = -1 := by
  have hodd : p%2=1 := Nat.odd_iff.mp ((@Fact.out p.Prime _).odd_of_ne_two (by omega))
  have hpow : (a : ZMod p)^(p/2)= -1 := by
    rw [hab, ← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_def, he,
      Nat.cast_pred (by omega : 0<p), ZMod.natCast_self, zero_sub]
  have h0 : (a : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : p/2 ≠ 0)] at hpow
    simp [eq_comm] at hpow
  apply (legendreSym.eq_neg_one_iff p).2
  intro hs
  have he := (ZMod.euler_criterion p h0).1 hs
  rw [hpow] at he
  rcases ZMod.neg_one_eq_one_iff.1 he with h | h <;> omega

private theorem prime_10223 : Nat.Prime 10223 := by
  apply prime_of_lucasCheck (a := 5) (factorization := [(2,1), (19,1), (269,1)])
  · intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · simp (disch := decide) only [lucasCheck, List.all_cons, List.all_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, powMod_fast]
    decide +kernel

private theorem prime_1473221 : Nat.Prime 1473221 := by
  apply prime_of_lucasCheck (a := 2) (factorization := [(2,2), (5,1), (7,1), (17,1), (619,1)])
  · intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · simp (disch := decide) only [lucasCheck, List.all_cons, List.all_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, powMod_fast]
    decide +kernel

private theorem prime_8101 : Nat.Prime 8101 := by
  apply prime_of_lucasCheck (a := 6) (factorization := [(2,2), (3,4), (5,2)])
  · intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · simp (disch := decide) only [lucasCheck, List.all_cons, List.all_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, powMod_fast]
    decide +kernel

private theorem prime_177752143 : Nat.Prime 177752143 := by
  apply prime_of_lucasCheck (a := 3) (factorization := [(2,1), (3,2), (23,1), (53,1), (8101,1)])
  · intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_8101
  · simp (disch := decide) only [lucasCheck, List.all_cons, List.all_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, powMod_fast]
    decide +kernel

private theorem prime_42660514321 : Nat.Prime 42660514321 := by
  apply prime_of_lucasCheck (a := 7) (factorization := [(2,4), (3,1), (5,1), (177752143,1)])
  · intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_177752143
  · simp (disch := decide) only [lucasCheck, List.all_cons, List.all_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, powMod_fast]
    decide +kernel

private theorem prime_8920298079412249256614381756389001995296440321 : Nat.Prime 8920298079412249256614381756389001995296440321 := by
  apply prime_of_lucasCheck (a := 23) (factorization := [(2,74), (3,1), (5,1), (7,2), (10223,1), (1473221,1), (42660514321,1)])
  · intro f h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_10223
    · exact prime_1473221
    · exact prime_42660514321
  · simp (disch := decide) only [lucasCheck, List.all_cons, List.all_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, powMod_fast]
    decide +kernel

private def hugeRoot : ℕ := 188894659314785808547841
private def hugePrime : ℕ := 8920298079412249256614381756389001995296440321
private local instance : Fact hugePrime.Prime := ⟨prime_8920298079412249256614381756389001995296440321⟩

/-- An exact 47-digit hard odd-square degree proved nonsquare with no
degree-sized polynomial or resultant arithmetic. -/
theorem discr_nonsquare_large_odd_square :
    ¬ IsSquare (Yamamura.truncatedLog (188894659314785808547841^2)).discr := by
  change ¬ IsSquare (Yamamura.truncatedLog (hugeRoot^2)).discr
  apply discr_nonsquare_swap_offset_three (p := hugePrime) prime_8920298079412249256614381756389001995296440321
    (by decide) hugeRoot (by decide) (by decide) (by decide) (by decide)
  · apply neg_character_of_powMod (b := hugePrime-39) (by decide)
    · rw [Nat.cast_sub (by decide : 39≤hugePrime), ZMod.natCast_self, zero_sub]
      rfl
    · rw [powMod_fast _ _ _ (by decide) (by decide)]
      decide +kernel
  · apply neg_character_of_powMod (b := 5599) (by decide) 5599 (by norm_num)
    rw [powMod_fast _ _ _ (by decide) (by decide)]
    decide +kernel

/-- The example really is in the third dyadic quarter; k=154. -/
theorem large_odd_square_in_third_quarter :
    6*2^154 ≤ 4*188894659314785808547841^2 ∧
      4*188894659314785808547841^2 < 7*2^154 := by decide

private local instance : Fact (Nat.Prime 61) := ⟨by decide⟩

/-- An actual zero survives the exact formula and is not a unit witness. -/
theorem singular_split_residue_225 : thirdBandResidue 61 224=0 := by
  have hχ : legendreSym 61 (-39)=1 := by
    apply (legendreSym.eq_one_iff 61 (by decide)).2
    exact ⟨12, by decide⟩
  have h := thirdBand_scaled_split (p:=61) (by decide) (by decide) 224 15 (by decide) hχ
  have hzero : (6^15+2^15-(traceSeq 15 : ZMod 61))=0 := by decide
  rw [hzero, mul_assoc] at h
  exact (mul_eq_zero.1 h).resolve_right (mul_ne_zero (div_ne_zero (by decide) (by decide)) (pow_ne_zero _ (by decide)))

end Yamamura.Research.NearFourthThirdBand
