# Odd-order two-shift negative Jacobi criterion is not pointwise sufficient

Refs #1 (target/exploration), [strategy](../strategies/odd-order-two-shift-prime-power.md).

Refuted auxiliary claim: every odd square n>1 has an odd r>1 dividing n-2 or n+2 with Jacobi(15,Phi_r(2))=-1 and a primitive negative-character prime p of exact order r in the second band 2p^e<=n<3p^e for some e>=1.

Take n=49. The shifts 47 and 51=3*17 have eligible orders exactly 17 and 51 by the Jacobi identity in the strategy. Any primitive p satisfies p>=2r+1>=35>49/2. Hence no admissible power, regardless of the factorization of the cyclotomic values. But p=19 does give a second-band witness: (2^49+1)/3=14 mod19, a nonzero quadratic nonresidue. Thus the obstruction is to the restricted order selection, not to Yamamura.

Replay: python3 Yamamura/Research/check_odd_order_two_shift.py. Exact local arithmetic passed; Lean/cache/unit tests/verifier not run. A variable-order criterion with guaranteed admissibility or a global discriminant argument remains necessary.
