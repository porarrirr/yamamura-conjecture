module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Kernel-Checked Finite Range Verification (`n < 53667`) for Band `m = 1`

Proves unconditionally (with zero `sorry`, zero `axiom`, and zero `native_decide`)
that every nonsquare integer `n ≡ 1 [MOD 4]` with `n < 53667` admits a Band `m = 1`
prime witness `p ∈ (n / 2, n)` with `¬ IsSquare (n : ZMod p)`.

All 13,301 nonsquare degrees `n ≡ 1 [MOD 4]` below `53667` (both composite and prime)
are covered by a hitting set of 67 certified odd primes via Euler's criterion, checked
by a binary-tree kernel reducer of recursion depth ≤ 11.
-/

namespace Yamamura.Research.EffectiveGrhNonsquareFinite

/-- Structurally recursive binary modular exponentiation for kernel reduction. -/
def powModFuel (fuel b e m acc : ℕ) : ℕ :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModFuel fuel' ((b * b) % m) (e / 2) m acc'

lemma powModFuel_eq (fuel b e m acc : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m acc % m = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModFuel]
  | succ fuel' ih =>
    unfold powModFuel
    split_ifs with he0 hodd
    · subst he0
      simp
    · have he_div : e / 2 < 2 ^ fuel' := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ, mul_comm] using he
      rw [ih ((b * b) % m) (e / 2) ((acc * b) % m) he_div]
      have hpow : b * (b * b) ^ (e / 2) = b ^ e := by
        rw [← pow_two, ← pow_mul, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, mul_assoc, hpow]
    · have he_div : e / 2 < 2 ^ fuel' := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ, mul_comm] using he
      rw [ih ((b * b) % m) (e / 2) acc he_div]
      have hpow : (b * b) ^ (e / 2) = b ^ e := by
        rw [← pow_two, ← pow_mul, show 2 * (e / 2) = e by omega]
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, hpow]

lemma not_isSquare_of_powModFuel {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp_lt : p < 2 ^ 16)
    (hpow : powModFuel 16 (n % p) ((p - 1) / 2) p 1 = p - 1) :
    ¬ IsSquare (n : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have he_lt : (p - 1) / 2 < 2 ^ 16 := by omega
  have hmod : n ^ ((p - 1) / 2) % p = p - 1 := by
    have h1 := powModFuel_eq 16 (n % p) ((p - 1) / 2) p 1 he_lt
    rw [hpow, Nat.mod_eq_of_lt (by omega : p - 1 < p), one_mul] at h1
    rw [Nat.pow_mod, ← h1]
  have hzmod : (n : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have hcast : ((n ^ ((p - 1) / 2) % p : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [hmod]
    rw [ZMod.natCast_mod, Nat.cast_pow] at hcast
    have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      have hp_ge1 : 1 ≤ p := hp.one_lt.le
      rw [Nat.cast_sub hp_ge1, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hcast, hp1]
  rintro ⟨r, hr⟩
  have hr2 : (n : ZMod p) = r ^ 2 := by rw [pow_two, hr]
  have hpodd : 2 * ((p - 1) / 2) = p - 1 := by
    have := hp.eq_two_or_odd
    omega
  have hrpow : r ^ (p - 1) = -1 := by
    rw [← hpodd, pow_mul, ← hr2, hzmod]
  by_cases hr0 : r = 0
  · subst hr0
    rw [zero_pow (by have := hp.two_le; omega : p - 1 ≠ 0)] at hrpow
    have h10 : (1 : ZMod p) = 0 := by
      have := congrArg Neg.neg hrpow
      simpa using this.symm
    exact one_ne_zero h10
  · have hfermat : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
    rw [hfermat] at hrpow
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc
          (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [← hrpow]
          _ = 0 := neg_add_cancel 1
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega

/-- Checks a single integer `n = 4 * k + 1` against square hint `r` and prime list `ps`. -/
def checkOne (ps : List ℕ) (k r : ℕ) : Bool × ℕ :=
  let n := 4 * k + 1
  let r' := if r * r < n then r + 2 else r
  let ok := r' * r' == n ||
    ps.any (fun p => n / 2 < p && p < n && powModFuel 16 (n % p) ((p - 1) / 2) p 1 == p - 1)
  (ok, r')

/-- Binary-tree checker covering `2 ^ depth` consecutive values `k ∈ [start, start + 2 ^ depth)`. -/
def checkTree (ps : List ℕ) (depth start r : ℕ) : Bool × ℕ :=
  match depth with
  | 0 => checkOne ps start r
  | d + 1 =>
    let res1 := checkTree ps d start r
    if res1.1 then checkTree ps d (start + 2 ^ d) res1.2 else (false, res1.2)

lemma checkTree_sound (ps : List ℕ) (depth start r : ℕ)
    (hps : ∀ p ∈ ps, p.Prime ∧ p ≠ 2 ∧ p < 2 ^ 16)
    (hcheck : (checkTree ps depth start r).1 = true) :
    ∀ k, start ≤ k → k < start + 2 ^ depth →
      ¬ IsSquare (4 * k + 1) →
      ∃ p : ℕ, p.Prime ∧ (4 * k + 1) / 2 < p ∧ p < 4 * k + 1 ∧
        ¬ IsSquare ((4 * k + 1 : ℕ) : ZMod p) := by
  induction depth generalizing start r with
  | zero =>
    intro k hk1 hk2 hnsq
    have hkeq : k = start := by omega
    subst hkeq
    simp only [checkTree, checkOne, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck with hsq | ⟨p, hp_mem, ⟨⟨hgt, hlt⟩, hpow⟩⟩
    · exfalso
      exact hnsq ⟨_, hsq.symm⟩
    · rcases hps p hp_mem with ⟨hp, hp2, hplt⟩
      exact ⟨p, hp, hgt, hlt, not_isSquare_of_powModFuel hp hp2 hplt hpow⟩
  | succ d ih =>
    unfold checkTree at hcheck
    have h1 : (checkTree ps d start r).1 = true := by
      cases h : (checkTree ps d start r).1
      · simp [h] at hcheck
      · rfl
    have h2 : (checkTree ps d (start + 2 ^ d) (checkTree ps d start r).2).1 = true := by
      simpa [h1] using hcheck
    intro k hk1 hk2 hnsq
    by_cases hk : k < start + 2 ^ d
    · exact ih start r h1 k hk1 hk hnsq
    · have hk2' : k < start + 2 ^ d + 2 ^ d := by
        rw [pow_succ, mul_two] at hk2
        omega
      exact ih (start + 2 ^ d) (checkTree ps d start r).2 h2 k (by omega) hk2' hnsq

/-- The 67 odd primes forming a Band `m = 1` hitting set for all nonsquare `n ≡ 1 [MOD 4]`
    with `n < 53667`. -/
def witnessPrimes : List ℕ :=
  [27011, 26891, 27103, 26839, 26881, 27091, 26627, 26387, 26423, 26479, 26393, 26431,
   13331, 13523, 13219, 13613, 13259, 13163, 13127, 13147, 13339,
   6779, 6619, 6563, 6653, 6547, 6691, 6427, 5651, 5443,
   3251, 3299, 3323, 3067, 3011, 2659, 2503, 2531, 2543, 2521,
   1307, 1283, 1291, 1277, 1303, 859, 659, 647, 563, 587, 439,
   283, 311, 307, 251, 179, 163, 131, 107, 59, 61, 31, 23, 29, 19, 11, 3]

lemma witnessPrimes_spec : ∀ p ∈ witnessPrimes, p.Prime ∧ p ≠ 2 ∧ p < 2 ^ 16 := by
  intro p hp
  simp only [witnessPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide, by decide⟩

private def ps0 : List ℕ :=
  [6779, 6619, 6563, 6653, 6547, 6691, 6427, 5651, 5443, 3251, 3299, 3323, 3067, 3011, 2659,
   2503, 2531, 2543, 2521, 1307, 1283, 1291, 1277, 1303, 859, 659, 647, 563, 587, 439, 283,
   311, 307, 251, 179, 163, 131, 107, 59, 61, 31, 23, 29, 19, 11, 3]

private def ps1 : List ℕ :=
  [13331, 13523, 13219, 13613, 13259, 13163, 13127, 13147, 13339,
   6779, 6619, 6563, 6653, 6547, 6691, 6427, 5651, 5443]

private def ps2 : List ℕ :=
  [13331, 13523, 13219, 13613, 13259, 13163, 13127, 13147, 13339]

private def ps3 : List ℕ :=
  [27011, 26891, 27103, 26839, 26881, 27091, 26627, 26387, 26423, 26479, 26393, 26431,
   13331, 13523, 13219, 13613, 13259, 13163, 13127, 13147, 13339]

private def ps4 : List ℕ :=
  [27011, 26891, 27103, 26839, 26881, 27091, 26627, 26387, 26423, 26479, 26393, 26431]

private lemma subset_spec {ps : List ℕ} (hsub : ∀ p ∈ ps, p ∈ witnessPrimes) :
    ∀ p ∈ ps, p.Prime ∧ p ≠ 2 ∧ p < 2 ^ 16 :=
  fun p hp => witnessPrimes_spec p (hsub p hp)

private lemma ps0_sub : ∀ p ∈ ps0, p ∈ witnessPrimes := by decide
private lemma ps1_sub : ∀ p ∈ ps1, p ∈ witnessPrimes := by decide
private lemma ps2_sub : ∀ p ∈ ps2, p ∈ witnessPrimes := by decide
private lemma ps3_sub : ∀ p ∈ ps3, p ∈ witnessPrimes := by decide
private lemma ps4_sub : ∀ p ∈ ps4, p ∈ witnessPrimes := by decide

private lemma tree0 : (checkTree ps0 11 0 1).1 = true := by decide
private lemma tree1 : (checkTree ps1 11 2048 89).1 = true := by decide
private lemma tree2 : (checkTree ps2 11 4096 127).1 = true := by decide
private lemma tree3 : (checkTree ps3 11 6144 155).1 = true := by decide
private lemma tree4 : (checkTree ps4 11 8192 181).1 = true := by decide
private lemma tree5 : (checkTree ps4 11 10240 201).1 = true := by decide
private lemma tree6 : (checkTree ps4 10 12288 221).1 = true := by decide
private lemma tree7 : (checkTree ps4 7 13312 229).1 = true := by decide

/-- Unconditional kernel-checked Band `m = 1` prime witness theorem for all nonsquare
    `n ≡ 1 [MOD 4]` with `n < 53667`. -/
public theorem finite_range_band_one_witness :
    ∀ n : ℕ, n < 53667 → n % 4 = 1 → ¬ IsSquare n →
      ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n ∧
        ¬ IsSquare (n : ZMod p) := by
  intro n hlt hmod hnsq
  set k := n / 4
  have hn_eq : n = 4 * k + 1 := by omega
  have hk_lt : k < 13440 := by omega
  rw [hn_eq] at hnsq ⊢
  by_cases h0 : k < 2048
  · exact checkTree_sound ps0 11 0 1 (subset_spec ps0_sub) tree0 k (by omega) (by omega) hnsq
  · by_cases h1 : k < 4096
    · exact checkTree_sound ps1 11 2048 89 (subset_spec ps1_sub) tree1 k (by omega) (by omega) hnsq
    · by_cases h2 : k < 6144
      · exact checkTree_sound ps2 11 4096 127 (subset_spec ps2_sub) tree2 k (by omega) (by omega) hnsq
      · by_cases h3 : k < 8192
        · exact checkTree_sound ps3 11 6144 155 (subset_spec ps3_sub) tree3 k (by omega) (by omega) hnsq
        · by_cases h4 : k < 10240
          · exact checkTree_sound ps4 11 8192 181 (subset_spec ps4_sub) tree4 k (by omega) (by omega) hnsq
          · by_cases h5 : k < 12288
            · exact checkTree_sound ps4 11 10240 201 (subset_spec ps4_sub) tree5 k (by omega) (by omega) hnsq
            · by_cases h6 : k < 13312
              · exact checkTree_sound ps4 10 12288 221 (subset_spec ps4_sub) tree6 k (by omega) (by omega) hnsq
              · exact checkTree_sound ps4 7 13312 229 (subset_spec ps4_sub) tree7 k (by omega) (by omega) hnsq

end Yamamura.Research.EffectiveGrhNonsquareFinite
