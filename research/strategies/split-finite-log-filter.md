# Split-prime finite logarithm filter (candidate)

Refs #1, #2, #53. Primary role: mathematical research; target node, exploration. This concerns all odd degrees, not only prime powers, and uses a finite-logarithm filter rather than a radix-q DFT.

## Claim and proof

Let n>1 be odd, p be a prime with p=kn+1, and D=disc(F_n). All coefficients of F_n are p-integral. Set L_p(T)=sum_{j=1}^{p-1} T^j/j in F_p[T]. For any integer a,
```
L_p(a) = (1-a^p-(1-a)^p)/p mod p.
```
The numerator is divisible by p, and the polynomial quotient has coefficient (-1)^(j+1) binom(p,j)/p = 1/j mod p, using binom(p-1,j-1)=(-1)^(j-1) mod p. The p is divided out in Z, not in F_p. Thus evaluating the numerator modulo p^2 suffices.

The harmonic derivative/geometric-series factorization prerequisite is kernel-checked in `Yamamura.Research.SingularCyclotomicTaylor`. Let H be the subgroup of F_p^* of order k. For y in F_p^*, the finite geometric sum of h^j over H is k for k|j and zero otherwise. Since p does not divide k, it follows that
```
1 + sum_{h in H} L_p(h*y) = 1 + sum_{i=1}^n y^(ki)/i = F_n(y^k) mod p.
```
The k cosets' representatives are NOT used; there are n cosets of size k. A primitive generator g gives the n representatives y=g^j (0<=j<n), mapping bijectively to the n-th roots x=y^k. Exclude j=0. For k=2 this specializes to
```
F_n(y^2) = 1 + [2-(1-y)^p-(1+y)^p]/p mod p.
```
Consequently all n-1 critical values can be evaluated with at most p-1 finite-logarithm evaluations, each using two modular powers, i.e. O(p log p) modular multiplications once the generator is given. This is quasi-linear in p, not necessarily n if k is large, and is not a claim about the fastest possible polynomial evaluation algorithm.

Every nontrivial x mod p with x^n=1 lifts uniquely to z in Z_p by Hensel, since p does not divide n. For an arbitrary integral representative x, z-x is divisible by p. Since F'_n(x)=sum_{j=0}^{n-1}x^j=0 mod p and the polynomial coefficients are p-integral, Taylor expansion gives F_n(z)=F_n(x) mod p^2. This avoids explicit root lifting at precision two. If the critical value is zero modulo p but not modulo p^2, its valuation is exactly one and its unit residue is F_n(x)/p mod p. If its residue modulo p^2 vanishes, classify the computation as unknown, not as a local square. (Higher precision requires additional care.)

By the discriminant/resultant identity in Cullinan–Gajek-Leonard, D=(-1)^{n(n-1)/2} n product_{z^n=1,z!=1} F_n(z). If every singular residue is simple in the preceding valuation sense, let Z be their number and U be the product of nonsingular residues and divided singular lifts, times (-1)^{n(n-1)/2}n mod p. Then
```
v_p(D)=Z,  p^(-Z)D mod p=U.
```
The local nonsquare criterion is Z odd or U a quadratic nonresidue. A positive local-square classification does NOT establish a rational square. Computing the singular lifts by Horner costs O(n Z) additional modular multiplications (and modular inverses). No heuristic bound on Z is required for correctness.

## Exact computation

Python 3.13.5, standard-library script:
```
python3 Yamamura/Research/split_finite_log_filter.py
python3 Yamamura/Research/split_finite_log_filter.py --independent
```
The second command requires SymPy. The main experiment was executed locally using an identical main algorithm: 59 odd-degree split-prime pairs with p<=150 compared to direct Horner at every critical residue. Independent rational discriminants (SymPy) were checked for 44 pairs with odd n=3..21 and p<=150, comparing valuation and normalized unit whenever resolved.

For all odd roots a=3..499 and n=a^2 with p=2n+1 prime (38 pairs), the exact local results are 11 odd valuations, 13 even-valuation nonsquare units, 14 local squares and zero unknowns. First examples: n=81,p=163,v=1,U=125; n=1089,p=2179,v=2,U=972 (nonresidue); n=9,p=19,v=0,U=4 (local square). The first example overlaps #53; no assertion that any degree was previously uncertified. Main benchmark 27.87 seconds / 109832 KiB on the executing container.

## Failure of universal single-prime coverage and next obligation

The assertion that p=2n+1 whenever prime always gives a witness is false (n=9). Moreover for square n=a^2 and 3 not dividing a, p=2n+1 is divisible by 3 and composite. The root filter thus supplies a complementary variable-prime certificate, not an all-degree theorem. It may be applied for other even k with kn+1 prime. Dirichlet gives infinitely many such primes for a fixed n, but not a sign or valuation condition; trying to infer existence of a witness from Dirichlet alone is a logical gap.

First unresolved mathematical goal: find for every surviving n a split prime with odd valuation or nonsquare normalized unit (or a different global criterion). This claim is not assumed. Restricting to split primes may itself be an obstruction: a quadratic discriminant extension contained in Q(zeta_n) would make all unramified split primes square witnesses in the wrong direction. For n a square, one can separately investigate whether the discriminant squareclass lies in a quadratic subfield of Q(zeta_n). Even exclusion of this possibility alone would not establish nonsquareness without a nontriviality argument.

The geometric-series algebra prerequisite is now formalized. First remaining formal goal: prove the finite-field root-of-unity filter sum from it and identify the finite logarithm coefficient via binomial arithmetic. Then formalize stationary evaluation and connect to the resultant. Lean/lake absent locally; standard tests and verifier NOT RUN. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Target, proof graph and active route unchanged. No formal status claimed.
