# Detect odd discriminant valuations without lifting roots

Refs #1, #2, #3. Let p be any prime not dividing n, G=1+X+…+X^(n−1),
q=p^e the largest p-power at most n, A=qF_n in Z_p[X], and
R=Res(G,A). Bar denotes reduction modulo p. Define D=gcd(Ḡ,Ā), monic,
E=Ḡ/D, k=deg D. For an arbitrary monic coefficient lift D* of D
to Z_p[X], put B=A mod D*. Then B reduces to zero modulo p. Set
C=(B/p) mod p. For D=1 set Res(D,C)=1.

**Claim.** R is divisible by p^k and
`(R/p^k) mod p = Res(D,C) Res(E,Ā)`.
In particular, when Res(D,C) is nonzero, v_p(R)=k. If C shares a
factor with D, the formula proves at least one more p-adic digit of
divisibility but does not give an exact valuation.

**Proof.** Since p does not divide n, the n-th roots are distinct modulo
p and lift uniquely to n-th roots of unity in a finite unramified
extension of Q_p. The nontrivial ones are exactly the roots of G;
none reduces to 1. Over the same unramified field, each of the k roots
alpha_bar of D lifts uniquely to a root beta of D* by simple-root Hensel,
and to a root alpha of G. They agree modulo p. The first-order Taylor
formula and A' = qG give A(beta) ≡ A(alpha) mod p^2, since the linear
term vanishes at alpha. As B(beta)=A(beta), this means A(alpha)/p
reduces to C(alpha_bar). The other roots of G give exactly the unit
factors from E. Multiply these identities using the monic resultant
product; descent to F_p follows since the residue is a polynomial
resultant over F_p. This also shows why arbitrary monic lifts D*
give the same answer. The computation therefore avoids constructing
the Hensel roots even though the proof uses their existence.

For n≡1 mod 4, disc(F_n)=n q^(−(n−1)) R. Here p∤n and n−1 is
even, so odd k and nonzero leading unit certify nonsquareness.
At odd p and even k the Legendre symbol of n times the leading
unit could also be used; the scan below counts only odd valuations.

## Reproduce and falsify

`node Yamamura/Research/critical_resultant_mod_p2.js 401 73`

- 367 exact comparisons for 2≤n≤36 and p<40, p∤n, against BigInt
  Bareiss determinants of multiplication by lcm(1,…,n) F_n in
  Z[X]/(G). The two scalings differ by the p-unit lcm/q, so the
  leading units must differ by its (n−1)-st power. All matched.
- 28 singular residues and two higher-cancellation controls in that
  independent comparison: (n,p,k)=(16,5,2),(30,11,1).
- At n=5,9,…,401, primes p≤73 with p∤n give 46 odd-valuation witness
  pairs for 30 distinct degrees, including square degrees 25 and
  225. The unit-only test of #2 cannot use these exact (n,p) pairs.
  Odd k alone is not a witness: (245,11),(265,11),(345,11) have k=1
  but zero leading unit.
- Executed in V8 with exact modular integer and BigInt arithmetic.
  The standalone computations are not formal verification.

The first formal goal is now kernel-checked in
`Yamamura.Research.StationaryTaylorCongruence` as
`eval_eq_eval_of_sub_sq_eq_zero_of_derivative_eval_eq_zero`: if `(b-a)^2=0`
and the derivative is stationary at `a`, then `f.eval b=f.eval a`.
The monic resultant product in an unramified splitting setting remains
unformalized. Next mathematical question: can degrees
escaping the dyadic square-class criterion force a prime with an
odd-degree gcd and nonzero leading unit, or can one force failures
for growing prime ranges? No claim on all degrees.
