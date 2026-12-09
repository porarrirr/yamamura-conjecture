# General prime-power cyclotomic trace norm (candidate)

Refs #1, #69, #70, #73, #81, #83. Target/exploration, mathematical research; geometric trace algebra is Lean verified, while norm recursion/certificates are not. This extends #81 beyond q=3 and the full cross-level audit beyond the degrees already checked in #70/#81. No change to the fixed target, selected route or proof graph.

## 1. Exact trace recursion for any odd prime q

Let N=q^t, t>=2, h=N/q, K_t=Q(z) with z primitive of order N and y=z^q, so K_(t-1)=Q(y). Every automorphism over K_(t-1) sends z to z*w^i where w=z^h and 0<=i<q. For a polynomial A in Z[X] reduce its coefficient array modulo X^N-1, then modulo Phi_N=1+X^h+...+X^((q-1)h). Specifically, subtract the last h coefficients from each of the earlier q-1 blocks, setting the last block to zero. The remaining coefficients are the unique integral power-basis representation.

For k=1,...,q let A_k be the reduced array for A(X)^k. The sum of the kth powers of the q conjugates of A(z) equals T_k=q sum_i A_k[qi] y^i: a geometric sum over w^j vanishes unless q divides the exponent, in which case it is q. This identity holds with signed integer coefficients, including when A(z)=0. Put E_0=1 and compute in Z[y] by Newton's identities
```
k E_k = sum_(j=1)^k (-1)^(j-1) E_(k-j) T_j.
```
Each E_k is the elementary symmetric function of conjugates; it is an algebraic integer fixed by the relative Galois group, hence belongs to the ring of integers Z[y]. In the unique integral power basis, after reducing the right-hand side modulo Phi_h each coefficient is divisible by k. Thus all divisions are exact and E_q is the relative norm. Recurse to t=1, where the product over the q-1 automorphisms is computed modulo Phi_q and its only nonzero coefficient can be the rational constant. Transitivity proves that the algorithm computes Res(Phi_N,A), without approximation or prime factorization. This applies to any integral A, not just the logarithm.

For speed use one signed packed-integer product for each cyclic convolution: if both arrays have length N, bound each linear convolution coefficient in absolute value by C=N max|a_i| max|b_i|. Choose byte radix B>2C. Encode signed arrays by positional evaluation at B; adding C to every coefficient of the product gives digits between 0 and 2C with no carry. Recover the 2N-1 signed coefficients by subtracting C from each decoded digit, then fold exponents modulo N. The zero-input case is handled separately. This uses q multiplications at size N and q(q+1)/2 at size h per relative layer (plus reductions), rather than a large integer resultant determinant. It does not make any claim of polynomial-time complexity in log N.

## 2. Pointwise private witnesses for four more square degrees

For n=q^a define L=lcm(1,...,n), A=L F_n and R_t=Res(Phi_(q^t),A) for 1<=t<=a. Write S_t for R_t with every prime dividing L stripped to its full multiplicity, by repeated gcd. For odd n, disc(F_n)=(-1)^(n(n-1)/2) n prod R_t / L^(n-1). In the following four degrees n is a square and n=1 mod4. All R_t are strictly positive in the exact replay. For each t, S_t is nonsquare, and for distinct t,u, gcd(S_t,S_u)=1. Hence each layer has its own odd-valuation prime p>n absent from every other layer; each such prime witnesses a nonsquare full discriminant. No search cutoff on p is used.

| n | bit lengths of S_t in order |
|---|---|
| 625=5^4 | 3617,18100,90543,452715 |
| 289=17^2 | 6775,115194 |
| 361=19^2 | 9403,178696 |
| 529=23^2 | 16827,387230 |

These are ten private nonsquare factors and nine pairwise gcds; not new infinite degree families. The theorem of #73 precludes inferring universal private support from them.

## 3. Unbounded large-prime support exclusion at n=625

Use #69's relative-basis criterion and support bound: for p>n dividing R_a, b=ord_q(p), u=v_q(p^b-1) must exceed a/2. If u<a, set s=q^(a-u), M=q^u. In the residue field a primitive root z of order n has relative degree s over F_p(z^s). Hence the vanishing of F_n at z implies the simultaneous vanishing at y=z^s of
C_0(Y)=L+sum_(j=1)^M (L/(sj))Y^j and C_1(Y)=sum_(j=0)^(M-1)(L/(sj+1))Y^j.
Such p divides both resultants with Phi_M. At n=625, the only remaining case u<a is u=3. The exact stripped gcd of these two resultants is 1, eliminating every p>625 with u=3, not merely a bounded sample. Consequently u>=4. The residue degree of p in Q(zeta_625) is then b dividing 4, so odd norm valuation forces b=1 by the unramified norm valuation formula. **Every p>625 of odd primitive-norm valuation must satisfy p=1 mod 625.** Combined with section 2, there exists a prime of this congruence class giving a private odd full-discriminant valuation. This result is conditional on the general support lemma in #69 (not yet Lean-checked), while the exact private certificate in section 2 is independent of it.

## 4. Replay and status

Command: python3 Yamamura/Research/prime_power_trace_norm.py 5,4 17,2 19,2 23,2

Python 3.13.5, SymPy 1.14.0. 32 independent signed random polynomial norm comparisons with SymPy resultants and 32 direct cyclic convolution controls, ten nonsquare tests, nine pairwise gcds, one block-resultant gcd all passed. Wall time 51.76 s; peak RSS 151192 KiB. The code checks the exact divisibility by k in every relative step. No probabilistic inference.

Lean/lake/elan absent; git ls-remote failed DNS. Cache, Lean candidate, standard unit tests and verifier NOT RUN. `PrimePowerTraceNorm.lean` kernel-checks the geometric sum and trace alternative, not the field-norm theorem. First unresolved formal goal: establish the trace of monomials and linearity, the integral power basis, Newton identities and norm transitivity; the finite certificates must also be independently kernel-checked if incorporated in the selected proof. Next: lake exe cache get; lake env lean Yamamura/Research/PrimePowerTraceNorm.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining obstacle: prove pointwise nonsquareness for unbounded n, including the split-prime overlaps in #73. A generalized norm algorithm removes a computational obstruction to exact audits, not this mathematical obstruction. Next use faster packed integer multiplication for higher exponents and seek an actual uniform inequality or congruence forcing a private odd valuation or preserving the unit when cancellation occurs. Do not promote candidate results to formal or linked graph status.
