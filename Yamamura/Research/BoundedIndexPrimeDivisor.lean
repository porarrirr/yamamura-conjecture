module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.BoundedIndexPrimeDivisor

/-- Bounded-index prime-support exclusion: a prime larger than the index bound
dividing `k*p^f` must be the underlying prime `p`. -/
public theorem eq_prime_of_prime_dvd_mul_prime_pow_of_gt {q p k K f : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hk : 0 < k) (hK : k ≤ K) (hqK : K < q)
    (hdvd : q ∣ k * p ^ f) : q = p := by
  rcases hq.dvd_mul.mp hdvd with hqk | hqp
  · have hqle : q ≤ k := Nat.le_of_dvd hk hqk
    omega
  · have hqdivp : q ∣ p := hq.dvd_of_dvd_pow hqp
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdivp

end Yamamura.Research.BoundedIndexPrimeDivisor
