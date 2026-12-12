import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod

namespace Yamamura.Research.RoughQuadraticOrientationGap

def Rough (K M : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ M → r ≠ 2 → K < r

private theorem odd_large {K M f : ℕ} (h : Rough K M)
    (ho : Odd f) (h1 : 1 < f) (hd : f ∣ M) : K<f := by
  have hp : (Nat.minFac f).Prime := Nat.minFac_prime (by omega)
  have hpf : Nat.minFac f ∣ f := Nat.minFac_dvd f
  have hn : Nat.minFac f ≠ 2 := by
    intro h2
    rw [h2] at hpf
    obtain ⟨a,ha⟩ := hpf
    obtain ⟨b,hb⟩ := ho
    omega
  exact lt_of_lt_of_le (h _ hp (dvd_trans hpf hd) hn) (Nat.le_of_dvd (by omega) hpf)

/-- Ruling out orders 1 and 2 turns every low-order weighted depth
into an integer multiple of four. -/
theorem order_four_dvd {K M f : ℕ} (h : Rough K M) (hd : f∣M)
    (hK : f≤K) (h1 : f≠1) (h2 : f≠2) : 4∣f := by
  rcases Nat.even_or_odd f with he|ho
  · obtain ⟨t,ht⟩ := he
    rcases Nat.even_or_odd t with hte|hto
    · obtain ⟨u,hu⟩ := hte
      exact ⟨u,by omega⟩
    · have ht1 : 1<t := by obtain ⟨u,hu⟩ := hto; omega
      have htf : t∣f := ⟨2,by omega⟩
      exact False.elim ((not_lt_of_ge (by omega : t≤K))
        (odd_large h hto ht1 (dvd_trans htf hd)))
  · have hf : 1<f := by obtain ⟨u,hu⟩ := ho; omega
    exact False.elim ((not_lt_of_ge hK) (odd_large h ho hf hd))

/-- An upper residue-degree contribution divisible by four makes the
two mod-four orientation flags equal to the lower single flag. -/
theorem orientation_gate (a b c d : ZMod 4) (hc : c=0) (hd : d=0) :
    (a-b+c-d=2 ↔ a-b=2) ∧ (b-a+c-d=2 ↔ a-b=2) := by
  rw [hc,hd,add_zero,sub_zero,add_zero,sub_zero]
  have h : ∀ x y : ZMod 4, y-x=2 ↔ x-y=2 := by decide
  exact ⟨Iff.rfl,h a b⟩

/-- Under even full rational parity the two content exponents then
have the same parity, namely that of either lower branch. -/
theorem content_gate (a b c d : ℕ) (hab : a%2=b%2)
    (hc : c%4=0) (hd : d%4=0) :
    min (a+c) (b+d)%2=a%2 ∧ min (b+c) (a+d)%2=a%2 := by
  constructor <;> simp only [min_def] <;> split <;> omega

def Q : ℕ := 180740441592181508729

theorem exact_q_minus_one : Q-1=8*22592555199022688591 := by decide

private def anchor : Bool :=
  let n := Q*Q
  let k := 2^n.log2
  Q%48==41 && Q%5198==5 && decide (3*k<2*n ∧ 4*n<7*k) &&
  (n/47^24==2) && (n/227^17==2) &&
  (Nat.powMod 11 23 47==46) && (Nat.powMod 1016801 23 47==1) &&
  (Nat.powMod 11 113 227==1) && (Nat.powMod 1016801 113 227==226)

theorem exact_anchor : anchor = true := by decide

end Yamamura.Research.RoughQuadraticOrientationGap
