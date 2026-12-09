module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Tactic.IntervalCases

/-! A kernel-replayed finite first-band witness checker. -/

@[expose] public section

namespace Yamamura.Research.FiniteFirstBandWitness

def powerStep (a p : ℕ) (b : Bool) (z : ℕ) : ℕ :=
  if b then (z*z*a)%p else (z*z)%p

/-- Modular exponentiation avoids ever allocating the full power. -/
def binaryPow (a e p : ℕ) : ℕ :=
  Nat.binaryRec (1%p) (fun b _ z => powerStep a p b z) e

theorem binaryPow_cast (a e p : ℕ) : ((binaryPow a e p : ℕ) : ZMod p) = (a : ZMod p)^e := by
  induction e using Nat.binaryRec with
  | zero => simp [binaryPow, ZMod.natCast_mod]
  | bit b e ih =>
    have h : binaryPow a (Nat.bit b e) p = powerStep a p b (binaryPow a e p) := by
      unfold binaryPow
      apply Nat.binaryRec_eq
      left
      simp [powerStep]
    rw [h]
    cases b
    · simp only [powerStep, Bool.false_eq_true, ite_false, ZMod.natCast_mod,
        Nat.cast_mul, ih, Nat.bit_false, two_mul, pow_add]
    · simp only [powerStep, ite_true, ZMod.natCast_mod, Nat.cast_mul, ih, Nat.bit_true,
        two_mul, pow_succ _ (e+e), pow_add]

theorem nonsquare_of_euler {n p : ℕ} (hp : p.Prime) (h2 : 2 < p)
    (h : binaryPow n (p/2) p = p-1) :
    ¬ IsSquare (n : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn1 : (n:ZMod p)^(p/2) = -1 := by
    rw [← binaryPow_cast n (p/2) p, h, Nat.cast_sub (show 1 ≤ p by omega), ZMod.natCast_self,
      Nat.cast_one, zero_sub]
  have h₂ : (1 : ZMod p) ≠ -1 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by
      have hh := congrArg (fun a : ZMod p => a+1) h
      simpa only [Nat.cast_ofNat, one_add_one_eq_two, neg_add_cancel] using hh
    exact (not_le_of_gt h2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h'))
  have hχ : jacobiSym (n:ℤ) p = -1 := by
    have he := legendreSym.eq_pow p (n:ℤ)
    rw [jacobiSym.legendreSym.to_jacobiSym, Int.cast_natCast, hn1] at he
    rcases jacobiSym.trichotomy (n:ℤ) p with hv|hv|hv
    · rw [hv, Int.cast_zero] at he
      exact False.elim ((neg_ne_zero.mpr one_ne_zero) he.symm)
    · rw [hv, Int.cast_one] at he
      exact False.elim (h₂ he)
    · exact hv
  simpa only [Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hχ

/-- Only these divisors need to be tried for arguments at most 2^17.
Completeness of the list is checked separately on the tiny interval. -/
def trialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

private def smallFactors : Array ℕ :=
  #[
   0, 0, 0, 0, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
   2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
   2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
   2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7,
   2, 11, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 11, 2, 5, 2, 3, 2, 0,
   2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 7, 2, 0, 2, 3, 2, 0, 2, 13, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
   2, 0, 2, 3, 2, 5, 2, 11, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11,
   2, 0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
   2, 0, 2, 3, 2, 5, 2, 13, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 7, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
   2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 7, 2, 17, 2, 3, 2, 0, 2, 5, 2, 3, 2, 13,
   2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7,
   2, 0, 2, 3, 2, 5, 2, 0, 2, 3, 2, 11, 2, 7, 2, 3, 2, 0, 2, 0, 2, 3, 2, 0, 2, 5, 2, 3, 2, 0,
   2, 19, 2]

set_option maxRecDepth 20000 in
private theorem small_classification :
    ∀ k : Fin 363, k.val < 2 ∨ k.val ∈ trialPrimes ∨
      (2 ≤ smallFactors[k.val]! ∧ smallFactors[k.val]! < k.val ∧ k.val % smallFactors[k.val]! = 0) := by
  decide +kernel

theorem trialPrimes_complete (p : Fin 363) (hp : p.val.Prime) : p.val ∈ trialPrimes := by
  rcases small_classification p with h|h|⟨h2,hlt,hmod⟩
  · exact False.elim (not_lt_of_ge hp.two_le h)
  · exact h
  · obtain h | h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod)
    · omega
    · omega

theorem trialPrimes_prime (p : ℕ) (h : p ∈ trialPrimes) : p.Prime := by
  have htest : trialPrimes.all (fun k => decide (2 ≤ k ∧ k ≤ 362) &&
      (List.range 20).all (fun j => decide (j < 2 ∨ k < j*j ∨ k % j ≠ 0))) = true := by decide +kernel
  have hh := List.all_eq_true.mp htest p h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hh
  obtain ⟨⟨hp2,hpmax⟩,hnodvd⟩ := hh
  rw [Nat.prime_def_le_sqrt]
  refine ⟨hp2, fun j hj hjs hdiv => ?_⟩
  have hj20 : j < 20 := hjs.trans_lt (Nat.sqrt_lt.mpr (hpmax.trans_lt (by decide)))
  rcases hnodvd j hj20 with hlt | hsq | hh
  · omega
  · exact (not_lt_of_ge (Nat.le_sqrt.mp hjs)) hsq
  · exact hh (Nat.mod_eq_zero_of_dvd hdiv)

/-- Product of all primes ≤362, supplied as a literal to make the checker fast. -/
def trialProduct : ℕ := 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990

theorem trialProduct_eq : trialProduct = trialPrimes.prod := by decide

/-- For the large entries, a single exact gcd replaces trial division. -/
def primeCheck (n : ℕ) : Bool :=
  if n < 363 then decide (n ∈ trialPrimes)
  else decide (n ≤ 131072) && decide (n.gcd trialProduct = 1)

private theorem dvd_list_prod {p : ℕ} {ps : List ℕ} (hp : p ∈ ps) : p ∣ ps.prod := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hp with rfl|h
    · exact dvd_mul_right _ _
    · exact (ih h).trans (dvd_mul_left _ _)

theorem primeCheck_sound {n : ℕ} (h : primeCheck n = true) : n.Prime := by
  unfold primeCheck at h
  split at h
  · exact trialPrimes_prime _ (decide_eq_true_eq.mp h)
  · rename_i hmin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hmax,hg⟩ := h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun m hm hm' hmn => ?_⟩
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hp' : p ≤ n.sqrt := (Nat.le_of_dvd (by omega) hpm).trans hm'
    have hp0 : p < 363 := hp'.trans_lt (Nat.sqrt_lt.mpr (hmax.trans_lt (by decide)))
    have hList := trialPrimes_complete ⟨p,hp0⟩ hp
    have hP : p ∣ trialProduct := trialProduct_eq ▸ dvd_list_prod hList
    have hdiv : p ∣ n.gcd trialProduct := Nat.dvd_gcd (hpm.trans hmn) hP
    rw [hg, Nat.dvd_one] at hdiv
    exact hp.ne_one hdiv

/-- Offset zero claims that the degree is prime. An entry at least 1000 gives a
square root after subtracting 1000. Other positive offsets mean `p = floor(n/2)+offset` and must pass all the witness checks. -/
def check (n offset : ℕ) : Bool :=
  if 1000 ≤ offset then decide ((offset-1000)^2=n)
  else if offset = 0 then primeCheck n
  else
    let p := n/2 + offset
    primeCheck p && decide (2 < p) && decide (n < 2*p) && decide (p < n) &&
      decide (binaryPow n (p/2) p = p-1)

def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | i, w::ws => check (4*i+1) w && checkList (i+1) ws

def WitnessBound (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → let n := 4*i+1
    ¬n.Prime → ¬IsSquare n →
      ∃ p : ℕ, p.Prime ∧ n<2*p ∧ p<n ∧ ¬IsSquare (n:ZMod p)

private theorem check_sound (n w : ℕ) (h : check n w = true)
    (hn : ¬ n.Prime) (hs : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ n<2*p ∧ p<n ∧ ¬IsSquare (n:ZMod p) := by
  unfold check at h
  split at h
  · rw [decide_eq_true_eq] at h
    exact False.elim (hs ⟨w-1000, by simpa only [pow_two] using h.symm⟩)
  · split at h
    · exact False.elim (hn (primeCheck_sound h))
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨hp,h2⟩,hlo⟩,hhi⟩,he⟩
      exact ⟨n/2+w,primeCheck_sound hp,hlo,hhi,nonsquare_of_euler (primeCheck_sound hp) h2 he⟩

private theorem checkList_at (i : ℕ) (ws : List ℕ) (h : checkList i ws = true)
    (j : ℕ) (hj : j < ws.length) :
    ∃ w, check (4*(i+j)+1) w = true := by
  induction ws generalizing i j with
  | nil => simp at hj
  | cons w ws ih =>
    simp only [checkList, Bool.and_eq_true] at h
    cases j with
    | zero => exact ⟨w, by simpa only [Nat.add_zero] using h.1⟩
    | succ j =>
      have hj' : j < ws.length := by simpa using hj
      obtain ⟨v,hv⟩ := ih (i+1) h.2 j hj'
      refine ⟨v, ?_⟩
      rwa [show i + (j+1) = (i+1)+j by omega]

theorem certifyList (lo hi : ℕ) (ws : List ℕ)
    (hsize : lo + ws.length = hi) (hcheck : checkList lo ws = true) : WitnessBound lo hi := by
  intro i hlo hhi n hnp hns
  have hsub : i-lo < ws.length := by omega
  obtain ⟨w,hw⟩ := checkList_at lo ws hcheck (i-lo) hsub
  rw [Nat.add_sub_of_le hlo] at hw
  exact check_sound n w hw hnp hns

theorem combine {lo mid hi : ℕ} (a : WitnessBound lo mid) (b : WitnessBound mid hi) :
    WitnessBound lo hi := by
  intro i h1 h2
  by_cases h : i < mid
  · exact a i h1 h
  · exact b i (by omega) h2

end Yamamura.Research.FiniteFirstBandWitness
