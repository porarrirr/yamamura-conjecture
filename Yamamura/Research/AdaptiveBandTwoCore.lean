module
public import Yamamura.Research.DiscriminantObstructions
public import Mathlib.Tactic.Primality.Lucas
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research.AdaptiveBandTwoCore

open Polynomial
open Mathlib.Tactic.Primality

inductive PrimeTree
  | small : ℕ → PrimeTree
  | step : ℕ → ℕ → List (PrimeTree × ℕ) → PrimeTree

namespace PrimeTree

def value : PrimeTree → ℕ
  | .small p => p
  | .step p _ _ => p

def checkFuel : ℕ → PrimeTree → Bool
  | 0, _ => false
  | _+1, .small p => decide (p≤257) && decide p.Prime
  | d+1, .step p a fs =>
    fs.all (fun f => checkFuel d f.1) &&
      lucasCheck p a (fs.map fun f => (f.1.value,f.2))

def check (t : PrimeTree) : Bool := checkFuel 64 t

theorem soundFuel (d : ℕ) (t : PrimeTree) (h : checkFuel d t = true) : t.value.Prime := by
  induction d generalizing t with
  | zero => simp [checkFuel] at h
  | succ d ih =>
    cases t with
    | small p =>
      simp only [checkFuel,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.2
    | step p a fs =>
      rw [checkFuel,Bool.and_eq_true,List.all_eq_true] at h
      change p.Prime
      apply prime_of_lucasCheck _ h.2
      intro f hf
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
      exact ih r.1 (h.1 r hr)

theorem sound (t : PrimeTree) (h : t.check = true) : t.value.Prime := soundFuel 64 t h

end PrimeTree

private theorem powMod_cast (a e p : ℕ) :
    (↑(powMod a e p) : ZMod p)=(a : ZMod p)^e := by
  rw [powMod_def,ZMod.natCast_mod,Nat.cast_pow]

private theorem nonsquare_of_euler {n p : ℕ} (hp : p.Prime) (h2 : 2<p)
    (h : powMod n (p/2) p=p-1) : ¬ IsSquare (n : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn1 : (n:ZMod p)^(p/2) = -1 := by
    rw [← powMod_cast n (p/2) p, h, Nat.cast_sub (show 1 ≤ p by omega),ZMod.natCast_self,
      Nat.cast_one,zero_sub]
  have h₂ : (1 : ZMod p) ≠ -1 := by
    intro h
    have hh := congrArg (fun a : ZMod p => a+1) h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by
      simpa only [Nat.cast_ofNat,one_add_one_eq_two,neg_add_cancel] using hh
    exact (not_le_of_gt h2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h'))
  have hχ : jacobiSym (n:ℤ) p = -1 := by
    have he := legendreSym.eq_pow p (n:ℤ)
    rw [jacobiSym.legendreSym.to_jacobiSym,Int.cast_natCast,hn1] at he
    rcases jacobiSym.trichotomy (n:ℤ) p with hv|hv|hv
    · rw [hv,Int.cast_zero] at he
      exact False.elim ((neg_ne_zero.mpr one_ne_zero) he.symm)
    · rw [hv,Int.cast_one] at he
      exact False.elim (h₂ he)
    · exact hv
  simpa only [Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hχ

/-- A witness can be checked without constructing the degree-n
polynomial or computing 2^n as an integer. -/
theorem nonsquare_of_second_euler (s p : ℕ) (hp : p.Prime) (h5 : 5≤p)
    (hs : s%2=1) (hlo : 2*p<s^2) (hhi : s^2<3*p)
    (he : powMod ((3*s^2*(powMod 2 (s^2) p+1))%p) (p/2) p=p-1) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  have hsq : s^2<p^2 := by
    rw [pow_two p]
    exact hhi.trans (Nat.mul_lt_mul_of_pos_right (by omega : 3<p) (by omega : 0<p))
  have hm : s^2%4=1 := by
    have hh : s=2*(s/2)+1 := by omega
    conv_lhs => rw [hh]
    rw [show (2*(s/2)+1)^2=4*((s/2)^2+s/2)+1 by ring]
    omega
  have hu := nonsquare_of_euler hp (by omega) he
  have hf := fun h => not_isSquare_discr_of_band2_nonsquare hp h5 hm hlo hhi hsq h
  apply hf
  simpa only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,powMod_cast] using hu

def check (s : ℕ) (t : PrimeTree) : Bool :=
  let n := s^2
  let p := t.value
  t.check && decide (5≤p) && decide (2*p<n) && decide (n<3*p) &&
    decide (powMod ((3*n*(powMod 2 n p+1))%p) (p/2) p=p-1)

theorem check_sound {s : ℕ} {t : PrimeTree} (hs : s%2=1) (h : check s t = true) :
    ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hp,h5⟩,hlo⟩,hhi⟩,he⟩
  exact nonsquare_of_second_euler s t.value (t.sound hp) h5 hs hlo hhi he

def table : ℕ → List PrimeTree → Bool
  | _, [] => true
  | s, t::ts => check s t && table (s+2) ts

def Witnesses (lo hi : ℕ) : Prop :=
  ∀ s : ℕ, lo≤s → s<hi → s%2=1 → ¬ IsSquare (Yamamura.truncatedLog (s^2)).discr

private theorem table_at (l : ℕ) (ts : List PrimeTree) (h : table l ts=true)
    (j : ℕ) (hj : j<ts.length) : ∃ t, check (l+2*j) t = true := by
  induction ts generalizing l j with
  | nil => simp at hj
  | cons t ts ih =>
    simp only [table,Bool.and_eq_true] at h
    cases j with
    | zero => exact ⟨t,by simpa using h.1⟩
    | succ j =>
      obtain ⟨u,hu⟩ := ih (l+2) h.2 j (by simpa using hj)
      exact ⟨u,by rwa [show l+2*(j+1)=l+2+2*j by omega]⟩

theorem certifyTable (lo hi : ℕ) (ts : List PrimeTree) (hlo : lo%2=1)
    (hsize : lo + 2*ts.length=hi) (hc : table lo ts = true) : Witnesses lo hi := by
  intro s hs0 hs1 hs
  obtain ⟨t,ht⟩ := table_at lo ts hc ((s-lo)/2) (by omega)
  rw [show lo+2*((s-lo)/2)=s by omega] at ht
  exact check_sound hs ht

theorem combine {a b c : ℕ} (h₁ : Witnesses a b) (h₂ : Witnesses b c) : Witnesses a c := by
  intro s hs0 hs1 hs
  by_cases h : s<b
  · exact h₁ s hs0 h hs
  · exact h₂ s (by omega) hs1 hs

end Yamamura.Research.AdaptiveBandTwoCore
