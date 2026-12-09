# Restricted minus-one witness route is not pointwise

Refs #1 (target), #151, and [strategy](../strategies/minus-one-primitive-band-witnesses.md).

1. False auxiliary claim: every odd squarefree d>1 has a prime p of exact ord_p(2)=d with (3/p)=-1. Counterexample d=21, Phi_21(2)=2359=7*337. The prime 7 has order 3, the prime 337 has order 21 and (3/337)=+1. The nonprimitive factor removes the negative Jacobi sign. The corrected candidate count accounts for at most one exceptional d per possible largest prime.
2. False restricted pointwise claim: every odd square n=s^2>1 in the hard dyadic quarter has an admissible second-band p of odd squarefree exact order d>1 dividing s and (3/p)=-1. Counterexample n=49, s=7, Q=32, with 48<=49<56. The only d is 7, Phi_7(2)=127 is prime; for every e>=1, 2*127^e>49. Hence no such witness, although #151 establishes a different witness p=19. This is not a counterexample to the conjecture.

Exact replay: python3 Yamamura/Research/check_minus_one_primitive_band.py 200000 100000. Python 3.13.5/SymPy 1.14.0 local arithmetic PASS. Lean and repository verifier not run. Retain this route for admissible cases, not as a sole pointwise completion route.
