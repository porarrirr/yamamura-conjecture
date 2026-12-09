# Diagonal Frobenius certificates in growing gaps above the degree

Refs #1 (target/exploration), #171 (fixed-gap reciprocal identity), #91 (reciprocal multiplicity and positive control). Primary role: mathematical research. Candidate prose proof; no Target, graph, route or Result changes.

## New uniform theorem

Let n>1 be odd, p=n+r prime, r>=2 even, F_n=1+sum_{j=1}^n X^j/j. Define L=lcm(1,...,r-1) and
    P_r(X)=L(1+X^r)+sum_{j=1}^{r-1} (L/j)(X^j+X^(r-j)).
Write r=2s. There is a degree-s integer trace polynomial T_r with P_r(X)=X^s T_r(X+X^-1). Let Q_i be its distinct primitive irreducible factors over Z, with positive leading coefficients a_i and degrees d_i. Define the monic Dickson polynomials D_0=2, D_1=Y, D_(j+1)=Y D_j-D_(j-1), and
    C_r=product_i |Res(Q_i(Y), Q_i(D_r(Y)))|.

Then C_r is a nonzero positive integer for EVERY even r>=2. Every simultaneous zero F_n(z)=F_n(z^-1)=0 at a nonidentity nth root z over an algebraic closure of F_p forces p|C_r. Moreover
    log_2 C_r <= r^3+r^2/2-r.
In particular there are no such reciprocal collisions whenever p>2^(r^3+r^2/2-r), including growing even gaps r <= (log_2(p)/2)^(1/3). This improves #171's universal certificate involving degrees r^f-1 up to f=r; its smaller single-composition resultant was only certified nonzero in a finite range. Here each individual resultant has second degree at most r^2/2, and no uniform irreducibility assertion about P_r or T_r is needed.

## Proof candidate

1. Reflection: the complete finite logarithm sum through p-1 satisfies T(z)+z^p T(z^-1)=0 by replacing j by p-j. Removing the last r-1 terms, using z^p=z^r, and restoring both constants gives L(F_n(z)+z^r F_n(z^-1))=P_r(z). All denominators are invertible since p>r. Thus a reciprocal collision implies P_r(z)=0.

2. Odd torsion exclusion (independent restatement of #171). Work over the localization at a prime over 2 in the cyclotomic integers of an odd-order root w. Reduction is injective on odd-order roots (X^d-1 is separable in characteristic 2). Write B=P_r/L. For r=2, B=(1+X)^2. For r=4, 3B=3+4X+3X^2+4X^3+3X^4, whose mod-2 reduction is 1+X^2+X^4=(1+X+X^2)^2, so any odd torsion zero has order 3; at a primitive cube root 3B(w)=-4w^2. Order 1 is excluded by positivity.

For r>=6 let J>=4 be the largest power of two strictly below r, so J<r<=2J. In J B(w) only the terms w^J+w^(r-J) survive modulo 2. Vanishing forces w^r=w^(2J) exactly. After this substitution, J B(w)/2 is integral at 2; mod 2 it equals w^J if r>3J/2, and w^J+w^(J/2)+w^(3J/2) otherwise. Indeed the j=J pair coincides, the j=J/2 and (if present) 3J/2 pairs coincide with each other, and every other coefficient including endpoints vanishes after division by 2. Hence only order 3 can survive, and r=2J mod 3 so r is not divisible by 3. For a primitive cube root w and r=3t+1,
    B(w)=(1+w)[1+sum_{i=0}^{t-1}(1/(3i+1)-2/(3i+2)+1/(3i+3))].
All summands are positive by convexity. For r=3t+2,
    B(w)=(1+w^2)[1+sum_{i=0}^{t-1}(-2/(3i+1)+1/(3i+2)+1/(3i+3))-2/(3t+1)].
For t=0 the bracket is -1; otherwise its first summand is -7/6 and all later summands and the last term are negative. Both cases exclude vanishing.

3. All complex zeros of P_r lie on the unit circle. Set A=F_(r-1), whose positive coefficients are nonincreasing. For |x|<1, (1-x)A(x)=1 minus a sum of positive multiples of positive powers of x whose coefficients sum to 1. The triangle inequality gives nonvanishing. Thus all roots alpha of A satisfy |alpha|>=1. Write A*=X^(r-1)A(1/X). For |x|<1, factorization and the identity |x-alpha|^2-|1-conj(alpha)x|^2=(|alpha|^2-1)(1-|x|^2) give |A*(x)|<=|A(x)| (A has real coefficients). Since B=A+X A*, B has no zeros inside the disk. Reciprocity and nonzero constant coefficient exclude zeros outside it. This proves the claim, including r=2.

By the recurrence D_j(z+z^-1)=z^j+z^-j. Thus T_r is obtained explicitly from the symmetric coefficient list of P_r, has leading coefficient L, and every root of T_r lies in [-2,2]: lift it to a nonzero complex z by the quadratic X^2-yX+1, then P_r(z)=0.

4. Diagonal nonvanishing: if Q_i and Q_i(D_r) had a common complex root, irreducibility over Q would imply Q_i divides Q_i(D_r). Hence D_r maps the finite nonempty root set of Q_i into itself, so it contains a periodic point y. Lift y=z+z^-1; if D_r^k(y)=y then z^(r^k)=z or z^-1 by the quadratic with trace y. The order of z therefore divides r^k-1 or r^k+1, both odd. But P_r(z)=0 contradicts step 2. Consequently every diagonal resultant is nonzero. This argument does not assume that distinct irreducible factors cannot map to each other.

5. In characteristic p>r all leading coefficients and the content of T_r are p-units, since they divide L. If P_r(z)=0, y=z+z^-1 is a root of some Q_i mod p. Frobenius gives y^p=z^r+z^-r=D_r(y), and Q_i(y^p)=Q_i(y)^p=0. Hence p divides the corresponding diagonal resultant. No factorization over F_p or bound on residue degree is required.

6. Size: for each complex root y of Q_i, D_r(y) lies in [-2,2] by the unit-circle trace identity. Thus |Q_i(D_r(y))|<=a_i 4^d_i. The resultant product formula gives
    |Res(Q_i,Q_i(D_r))|<=a_i^((r+1)d_i) 4^(d_i^2).
Since sum d_i<=s and product a_i<=L,
    log_2 C_r <= (r+1)s log_2 L+2s^2.
The elementary bound lcm(1,...,m)<=4^m follows by induction: lcm(1,...,m) divides lcm(1,...,ceil(m/2))*binom(m,floor(m/2)), as each new prime power contributes one exponent and the binomial valuation contains that exponent by the floor formula. For m>=2 the central binomial is <=2^(m-1) (for odd m there are two equal largest terms; for even m the neighboring two terms together are at least the central term). Substitution yields the displayed cubic bound.

## Exact audit

Python 3.13.5 / SymPy 1.14.0:
    python3 Yamamura/Research/check_diagonal_frobenius_gap.py --max-gap 24 --max-prime 150
Executed 12 exact trace factorizations and diagonal integer certificates (bit lengths 3,16,124,279,624,1149,1938,2377,4024,5841,7029,9696), 349 independent finite-field reflection and reciprocal gcd controls, 325 pairs excluded by C_r not divisible by p, and one actual collision, n=21,p=41,r=20, gcd X^2+11X+1 (already documented in #91). All checks passed; 10.27s, 132172 KiB RSS. This positive control demonstrates that the exceptional-prime restriction is not an unconditional collision exclusion. No claims of complete small-gap closure beyond existing #171.

## Handoff

Lean/lake/elan absent from PATH. Lean 4.36, cache, project tests and scripts/verify.py NOT RUN. First formal goal: for an irreducible polynomial Q over Q with a finite complex root set, prove that Q|Q(D_r) implies a periodic trace point, then the quadratic-lift odd-torsion contradiction. Connect to #171's odd-torsion and finite-log identities, then prove the unit-circle bound and resultant reduction. Commands:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

This is an auxiliary support exclusion, not pointwise discriminant nonsquareness. It affects reciprocal Frobenius collisions (even orbits already have even norm valuation), and can remove singular primes in growing near-degree windows, but says nothing about square characters of nonsingular values or isolated odd-orbit collisions. The remaining core obligation is a guaranteed nonsquare local class of the FULL discriminant for arbitrary residual degrees, rather than merely proving reciprocal noncollision. No formal or linked graph status is claimed.
