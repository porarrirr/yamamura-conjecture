module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.NineteenAdicParity

/-- Arithmetic endpoint of the unramified orbit argument.
The even-degree contribution is 2*b; the normalization e*(n-1) is even
when n is odd. The p-adic hypotheses needed to obtain this expression
are not formalized here. -/
theorem odd_valuation_endpoint (n e k b : ℤ)
    (hn : n % 2 = 1) (hk : k % 2 = 1) :
    (k + 2*b - e*(n-1)) % 2 = 1 := by
  have h : n - 1 = 2 * (n / 2) := by omega
  rw [h]
  have h' : k + 2*b - e*(2*(n/2)) = k + 2*(b-e*(n/2)) := by ring
  rw [h']
  omega

end Yamamura.Research.NineteenAdicParity
