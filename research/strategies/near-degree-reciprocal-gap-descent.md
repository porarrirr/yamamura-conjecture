# Reciprocal collisions above the degree: composite-support descent

Role: mathematical research. Scope: #1, target/exploration. Related #91, #139, #171, #180, #183. No change to Target, proof graph or active route. The independent concurrent #171 established the reflection identity and gaps 2,4,6; #180 gives a uniform diagonal trace certificate; #183 independently closes gap 8. The new contribution here is composite-modulus support descent with compressed finite-log evaluation and complete certificates for the remaining even gaps 10,12,14,16,18 (also independently replaying 2,4,6,8).

## Exact claim and proof

Let n>1 be odd, let g be a positive even integer at most 18, and let p=n+g be prime. Write F_n(X)=1+sum_{k=1}^n X^k/k. No nonidentity nth root z in an algebraic closure of F_p satisfies F_n(z)=F_n(z^(-1))=0. There is no bound on n or p in this claim.

Let L=lcm(1,...,g-1), and P be the primitive integer polynomial proportional to

    L(1+X^g+sum_{j=1}^{g-1}(X^j+X^(g-j))/j).

The content removed divides L, and p>g. Pairing coefficients of the complete finite log H_{p-1}(X) under k -> p-k gives, for z^n=1,

    F_n(z)+z^g F_n(z^(-1)) = 1+z^g+sum_{j=1}^{g-1}(z^j+z^(g-j))/j.

Hence a reciprocal collision implies P(z)=0. Because z^p=z^g, P(z^g)=0 as well. Let U be the integral polynomial obtained by clearing denominators in P(X^g) rem P over Q. All denominators have prime factors dividing L, because the leading coefficient of P divides L. Thus a collision forces p to divide R=abs(Res(P,U)); the script computes R nonzero for every gap in scope. Remove all prime factors at most g. No actual collision prime has been discarded.

## Composite support descent

There is no need to fully factor the initial (potentially very large) R. Maintain a modulus m and monic polynomial D, starting at P normalized modulo m. Compute

    D_next = gcd(D, D(X^g) rem D)

by Euclidean division using only unit leading coefficients. If all pivots are units, each operation commutes with reduction modulo every prime divisor p of m. A possible collision z has z^g=z^p and every polynomial in the computation has coefficients in F_p after reduction. Inductively z survives each gcd. If D reaches 1, no p|m can be a collision prime; if D stabilizes, retain m and D. Each nonstable successful step strictly lowers degree.

If a nonunit leading coefficient c is encountered, set d=gcd(c,m), with 1<d<m. Repeatedly divide m by gcd(current,d) until the residual a is coprime to d. If a>1 then the coprime moduli a and m/a cover the same prime support as m. If a=1, replace m by d, which has the same prime support as m and is strictly smaller. Restart descent on each new modulus. This procedure terminates, preserves every possible collision prime, and permits elimination without integer factorization. The optional quadratic-order splitting step uses the same nonunit mechanism and only partitions prime support; it never discards a prime based on an assumed order.

Factor only surviving moduli. GNU factor proposes the factors; verify their product and recursively prove each factor prime by the full-factorization form of Pocklington: for each prime q|p-1, find b with b^(p-1)=1 mod p and gcd(b^((p-1)/q)-1,p)=1. For any prime ell|p these conditions imply q^v_q(p-1)|ell-1 for every q, hence p-1|ell-1, forcing ell=p. Recursion terminates at 2. This avoids relying on probabilistic primality.

## Exact compressed check at arbitrarily large p

For each surviving certified prime p, set n=p-g and compute E=gcd(D,X^n-1) over F_p, removing X-1. The polynomial X^n-1 is squarefree, since n<p. It suffices to evaluate F_n modulo E. The integral polynomial

    T_p(X) = (1-X^p-(1-X)^p)/p

reduces to H_{p-1}(X) in F_p[X], by the binomial coefficient identity. Compute its numerator by binary modular exponentiation in (Z/p^2Z)[X]/E*, where E* is any monic integral lift. Monic division commutes with multiplication by p, so all remainder coefficients are divisible by p and dividing them by p gives T_p mod E. Since X^n=1 modulo E,

    F_n(X) mod E = 1 + T_p(X) + sum_{k=1}^{g-1} X^k/(g-k).

This uses only polynomial arithmetic of degree at most g, with O(log p) binary powering steps rather than O(p) harmonic summands. Compute gcd(E,F_n mod E). Its roots are exactly the reciprocal collisions: one implication follows by the descent; conversely E divides P and X^n-1 and the reflection identity forces F_n(z^(-1))=0 whenever F_n(z)=0.

## Reproducible exact evidence

Run from the repository root:

    python3 Yamamura/Research/check_near_degree_reciprocal.py --max-gap 18

Executed locally in Python 3.13.5, SymPy 1.14.0 and GNU coreutils factor 9.7. All 9 even gaps 2 through 18 passed. Across the gaps: 67 composite-modulus descent nodes, 67 certified gap-prime pairs, 28 pairs with a nonidentity nth-root candidate, 19 direct harmonic evaluations (n<100000) agreeing with the compressed evaluation, zero collisions. The separate full-degree comparison of gcd(G_n,F_n,reciprocal(F_n)) against the compressed algorithm passed all 207 pairs for even gaps 2 through 20 and p<=101. Exactly one positive control occurred, n=21, p=41, g=20, with common factor X^2+11X+1 (known from #91/#180). Wall time 20.29 seconds, peak RSS 131896 KiB for the completed local run. This is an exact finite certificate of an unbounded-degree claim, not a bounded prime scan.

Attempting gaps through 24 did not finish: gap 20 has a 77-digit surviving modulus 94450485029629831788967256556042416741578819199211354961036789576820209204129; factorization exceeded the attempted time limit. No exhaustive classification is asserted for gap 20 or higher; the known positive control already rules out universal reciprocal exclusion at g=20.

## Consequence and remaining obligation

Inversion-stable Frobenius orbits cannot contain singular roots at these primes. For example, for n=q^a with odd prime q and ord_q(g) even (when p=n+g is prime), inversion is a power of Frobenius modulo q^a. Then all nonidentity critical values are nonzero mod p, hence disc(F_n) is a p-adic unit. This is a nonsingularity claim, NOT a nonsquare-unit claim. In particular isolated odd Frobenius orbits and collisions between different root orders are not ruled out. The main unsolved obligation remains a guaranteed nonsquare local class or an independent global nonsquareness proof for every residual degree, especially odd squares. Do not confuse support exclusion with a proof of Yamamura.

## Handoff

Lean/lake/elan unavailable locally; git ls-remote failed with DNS resolution error. Lean/cache/project tests/verifier NOT RUN. Python exact replay passed as above; committed copy not rerun from a fresh checkout. Kernel-checked Euclidean remainder root preservation is in `Yamamura.Research.UnitPivotGcdDescent`. First remaining formal goal: prove that these monic Euclidean gcd computations reduce to the field gcd modulo every prime dividing the modulus. Then formalize prime-support splitting, the finite logarithm identity, quotient-lift evaluation, and resultant certificate. Next:

    python3 Yamamura/Research/check_near_degree_reciprocal.py --max-gap 18
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No formal or linked status promotion, no complete proof, no target or active-route change.
