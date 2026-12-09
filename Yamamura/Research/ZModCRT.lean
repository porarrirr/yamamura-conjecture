module

public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace Yamamura

/-- Generalized Chinese remaindering: compatible residue classes have a common lift,
unique modulo the least common multiple of the two moduli. -/
theorem nat_generalized_crt {T U a b : ℕ} (h : a ≡ b [MOD Nat.gcd T U]) :
    ∃ k : ℕ, k ≡ a [MOD T] ∧ k ≡ b [MOD U] ∧
      ∀ z : ℕ, z ≡ a [MOD T] → z ≡ b [MOD U] → z ≡ k [MOD Nat.lcm T U] := by
  let k := Nat.chineseRemainder' h
  refine ⟨k, k.prop.1, k.prop.2, ?_⟩
  intro z hzT hzU
  exact Nat.mod_lcm (hzT.trans k.prop.1.symm) (hzU.trans k.prop.2.symm)

end Yamamura
