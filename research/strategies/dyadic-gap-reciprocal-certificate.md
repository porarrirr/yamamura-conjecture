# Uniform dyadic above-degree gap reciprocal obstruction

Refs #1 (target/exploration), #171 (above-degree reciprocal identity and fixed-gap exceptional primes), #91/#84 (other reciprocal multiplicity restrictions). Primary role: mathematical research. No target, graph or active route change. This is a proof candidate, not Lean-verified.

## Exact new claims

For r=2^k with k>=3, put
    B_r(X)=1+X^r+sum_(j=1)^(r-1) (X^j+X^(r-j))/j,
    L=lcm(1,...,r-1), P_r=L B_r.
There is NO common algebraic root of B_r(X) and B_r(X^r) in characteristic zero. This is stronger than the absence of odd-order torsion roots in #171: the roots need not be torsion at all. Write h=r/2 and P_r(X)=X^h T_r(X+X^(-1)), with T_r in Z[Y]. Define S_0=2, S_1=Y, S_(j+1)=Y S_j-S_(j-1), and
    M_r=Res(T_r,T_r(S_r)).
Then M_r is a nonzero integer satisfying |M_r|<2^(3 r^3/2).

For EVERY odd n>1 and prime p=n+r, if some nonidentity nth root z over an algebraic closure of F_p satisfies F_n(z)=F_n(z^(-1))=0, then p divides M_r. In particular no such simultaneous root exists if 3r^3/2 <= log_2(p). This is a uniform growing-gap obstruction, not just a fixed-r asymptotic; r may grow with p. The exact r=8 certificate below removes ALL exceptional primes, without any upper cutoff. This extends #171's complete r=2,4,6 exclusions.

## 1. Characteristic-zero obstruction by 2-adic root valuations

The coefficient a_j of B_r is 1 at j=0,r and r/(j(r-j)) for 1<=j<r. Since r=2^k, v_2(r-j)=v_2(j) for 0<j<r, so v_2(a_j)=k-2v_2(j). The unique minimum of the coefficient valuations is 2-k<0 at j=r/2. Thus no root z in an algebraic closure of Q_2 has v_2(z)=0: the term at r/2 would have strictly smaller valuation than all other terms and the sum could not be zero.

If v_2(z)>=1, every nonconstant term has strictly positive valuation. Indeed j>=2v_2(j) for positive integers j (write j=2^a u and use 2^a>=2a for a>=1); for internal terms v_2(a_j z^j)>=k-2v_2(j)+j>=k>0. The leading term has valuation >=r and the constant term has valuation 0. Hence no such root exists. Reciprocity B_r(X)=X^r B_r(1/X) rules out v_2(z)<=-1 as well.

Finally a zero of a nonarchimedean sum must have its minimal term valuation attained at least twice. Since all coefficient valuations are integers, v_2(z)=(v_2(a_i)-v_2(a_j))/(j-i) for two distinct coefficient indices. We have already ruled out zero valuation, so
    1/r <= |v_2(z)| < 1
for EVERY algebraic root, without needing a Newton polygon theorem. If z^r were also a root, its valuation would have magnitude >=1, a contradiction. This excludes a common root in Q_2bar, and hence in characteristic zero: a common irreducible factor over Q would have a root in Q_2bar.

## 2. Trace compression and uniform size bound

Reciprocity and the recurrence for X^j+X^(-j) give T_r in Z[Y] of degree h, leading coefficient L. Also S_r(X+X^(-1))=X^r+X^(-r). The polynomial factorization over C is
    P_r(X)=L prod_(i=1)^h (X^2-t_i X+1),
where t_i are the roots of T_r with multiplicities. Consequently
    Res(P_r,P_r(X^r))=Res(T_r,T_r(S_r))^2=M_r^2.
To see the exact prefactors, the left resultant has leading coefficient contribution L^(r^2). Its paired root factors are z^(r^2/2) T_r(S_r(t_i)) and z^(-r^2/2) T_r(S_r(t_i)); their product is T_r(S_r(t_i))^2. On the right, the leading coefficient contribution to the unsquared resultant is L^(hr)=L^(r^2/2). This argument also works if some t_i=+/-2 or roots repeat. Section 1 proves M_r!=0.

The Euclidean coefficient norm of P_r and of P_r(X^r) is at most 2L sqrt(r+1), because each coefficient of B_r is <=2. Hadamard on the Sylvester matrix of dimensions r+r^2 therefore gives
    |M_r|^2 <= (2L sqrt(r+1))^(r+r^2).
For completeness L<=lcm(1,...,r)<=2^(2r-2). In fact for m a power of two, lcm(1,...,m)/lcm(1,...,m/2) divides binom(m,m/2): for each prime its exponent can increase by at most one, and if it does then the new prime power q in (m/2,m] contributes one to the binomial's valuation by the floor formula. Induction gives the claimed bound. Since r+1<=2^r, the logarithm base 2 of the last Hadamard bound is at most (r+r^2)(5r/2-1)<3r^3 for r>=8. Taking square roots proves the uniform bound.

## 3. Transfer to F_n and full nonsingularity in a restricted class

For odd n>1 and p=n+r prime, r even, write L_p(X)=sum_(j=1)^(p-1) X^j/j. The coefficient identity L_p(X)+X^p L_p(1/X)=0 holds in F_p by j -> p-j. The terms of L_p omitted from F_n-1 have indices p-j with 1<=j<r and coefficient -1/j. At an nth root z, z^p=z^r. Substitution gives exactly the #171 identity
    F_n(z)+z^r F_n(1/z)=B_r(z).
Thus simultaneous vanishing implies P_r(z)=0. Since p>r, p does not divide L. Frobenius gives P_r(z^r)=P_r(z^p)=0. By the resultant criterion (or the trace relation) p divides M_r. This proves the uniform exclusion.

For a positive integer n with all prime divisors q odd, suppose the values v_2(ord_q(2)) are all the SAME t>v_2(k), where r=2^k. The order of 2 modulo q^a differs from its order modulo q by an odd factor (kernel of reduction is a q-group). The orders of r modulo each q^a dividing n therefore have the same positive 2-adic valuation t-v_2(k). If J is their lcm, r^(J/2)=-1 modulo every q^a, since the order-two element of the units modulo an odd prime power is uniquely -1 and J divided by each order is odd. CRT gives r^(J/2)=-1 mod n. Because p=n+r, inversion on nth roots in characteristic p is a Frobenius power. Any common root of F_n and G_n=1+...+X^(n-1) would then also give a reciprocal common root. Whenever p does not divide M_r (in particular above the explicit bound), the entire resultant is therefore a p-unit. This is also unconditional in the gap-8 case of section 4, for example n=3^(2a) with p=n+8 prime, or n with all prime factors 3 mod 8 (or all 5 mod 8). These are conditional on p being prime, not assertions about infinitude of such primes.

## 4. Complete certificate for r=8

Exact trace resultant absolute value has complete prime factorization:
    2^40 3^7 5^3 7 * 13 * 41 * 101 * 461 * 503 * 1493
    * 2156111 * 74827 * 10823941762099 * 15695740259470181
    * 35533763805307607077333.
The checker verifies the exact product and recursive Lucas primality certificates with full p-1 factorizations, using trial division only up to 100000; no probable-prime assumption for the largest factor.

For each of the eleven primes p>8 in that list, compute gcd(P_8, X^(p-8)-1) mod p by binary modular exponentiation with a degree-8 modulus. This gcd is 1 except at p=41, where it is X^2+X+1, and p=503, where it is X-1. The latter is excluded by the nonidentity hypothesis. At p=41, n=33, direct reduction gives F_33 mod (X^2+X+1) = 13-14X, whose gcd with X^2+X+1 is 1. This closes every possible prime, including the enormous candidates, not only primes below a cutoff. Thus for every odd n>1 with n+8 prime, no nonidentity nth root is a simultaneous root of F_n and its reciprocal.

## 5. Verification, limitations and handoff

Python 3.13.5 / SymPy 1.14.0 exact local replay, equivalent source:
    python3 Yamamura/Research/check_dyadic_gap_reciprocal.py
PASS: r=8,16,32 trace resultants have 315,2513,24294 bits respectively; three independent full resultant-square identities and valuation profiles; all eleven eligible gap-8 primes with recursive exact primality certificates; 71 direct finite-field reciprocal identity checks for r=8,16,32 and p<130 with n>1. 6.10 s / 143332 KiB. The script does not infer the universal statement from the finite controls.

Lean/lake/elan absent; git ls-remote failed DNS. Lean, cache, standard repository tests and verifier NOT RUN. First formal goal: over a nonarchimedean valued field with v(2)=1, a sum with unique minimum term valuation is nonzero; specialize the coefficient valuation formula to r=2^k. Then derive the trace resultant identity and the finite gap-8 certificate. Next commands on the pinned Lean 4.36.0 checkout:
    python3 Yamamura/Research/check_dyadic_gap_reciprocal.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The actual target remains open. Nonsingularity is NOT a nonsquare-unit certificate; inverse-stable residue orbits in particular already have even valuation parity. Odd-degree isolated roots and cross-order cancellation are not ruled out. The next mathematical step is to control the quadratic character of the resulting unit, or find a degree-adaptive odd-valuation witness outside the reciprocal restrictions. No graph promotion, no literature priority claim, and no final theorem.
