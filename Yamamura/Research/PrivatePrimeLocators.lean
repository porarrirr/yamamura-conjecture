module

public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace Yamamura.Research.PrivatePrimeLocators

theorem explicit_primes : Nat.Prime 1796147 ∧ Nat.Prime 16438141 ∧
    Nat.Prime 1288873 ∧ Nat.Prime 14391919 := by norm_num

def check (n d p x z v : ℕ) : Bool :=
  (n<p) && (n%d==0) && ((p-1)%d==0) &&
  (Nat.powMod x d p==1) && (z%p==x) &&
  (Nat.powMod x p (p*p)==z) && (Nat.powMod z n (p*p)==1) &&
  (0<v) && (v<p)

theorem exact_basic_arithmetic :
    check 3249 19 1796147 279807 2773195567250 948917 = true ∧
    check 3249 9 16438141 12624702 264486347933938 7411614 = true ∧
    check 6561 729 1288873 29372 1497613744960 176404 = true ∧
    check 6561 729 14391919 10647741 102139718845283 7888371 = true := by decide +kernel

end Yamamura.Research.PrivatePrimeLocators
