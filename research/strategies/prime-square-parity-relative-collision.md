# Exact odd-ideal synchronization before and after relative norm

Refs #1 (target/exploration; scope comment 7549209290), #235/#253/#268/#301/#305/#340/#341/#345/#346/#348/#352/#356/#359/#360/#362/#363/#366/#367/#369/#370; latest metadata through #372. Mathematical research; not a universal proof. Credit #366 for same-field relative matching, #369 for the actual common-zero index and trace excess, #340 for odd residue-degree compression, #253/#305 for lift exclusion, #301/#283 for the leading-band individual norm method. The delta is to remove even *prime-ideal valuations before matching* and to compare the direct and relative indices exactly up to an integral square. No priority claim for ordinary collision ideals or local band reduction.

## 1. Actual fields and ideals

Let q be an odd prime, n=q², L=lcm(1,...,n), A=L(1+sum_{j=1}^n X^j/j). Set E=Q(zeta_(q²)+zeta_(q²)^(-1)), K=Q(zeta_q+zeta_q^(-1)), with compatible roots and [E:K]=q. Let G=Gal(K/Q), m=(q-1)/2. For B(z+z^-1)=A(z)A(z^-1), put a=B(zeta_q+zeta_q^-1), b=B(zeta_(q²)+zeta_(q²)^-1), c=N_(E/K)(b). These are the actual positive values of #341/#366; U=N_K(a), V=N_E(b)=N_K(c), not auxiliary norms.

For a nonzero integral ideal J of a ring of integers define odd(J)=prod_{P : v_P(J) odd} P. This is the squarefree ideal part (not the radical). Set X=odd((a)), Y=odd((b)), Z=odd((c)). All are coprime to q: A mod q is (L/q²)X^q², a nonzero monomial, hence the critical values are q-units.

For sigma in G use sigma(X) in K and its extension to E; no choice of a lift of sigma affects the extended ideal. Define the positive rational integers

    J_dir = prod_sigma N_E( sigma(X) O_E + Y ),
    J_rel = prod_sigma N_K( sigma(X) + Z ).

Here + denotes sum of integral ideals, so v of the sum is the minimum. This matches the same actual lower and upper values used in the synchronized trace construction, but replaces their principal ideals by their odd ideal parts first.

## 2. Exact theorem

Unconditionally for every odd prime q,

    J_rel | J_dir,       J_dir/J_rel is an integer square,
    sf(J_dir)=sf(J_rel)=gcd(sf(U),sf(V)).

For each rational prime p!=q put f=f_K(p), g=f_E(p), r=g/f. Since the degree of E/K is the odd prime q and p is unramified, r is 1 or q. Let k_A count the primes P|p in K with odd v_P(a), k_B count the primes Q|p in E with odd v_Q(b), and k_C count the primes P|p in K with odd v_P(c). The exact formulas are

    v_p(J_dir)=f g k_A k_B,
    v_p(J_rel)=f² k_A k_C.                                  (1)

Proof: in the abelian field K the stabilizer of each prime above p has size f. For each upper Q above P, exactly f k_A choices of sigma satisfy sigma(X) subset Q (after extension). Its contribution to the rational norm valuation is g if Q divides Y, zero otherwise. Summing gives the first formula. The same counting for primes of K gives the second. Both are true for arbitrary multiplicities of the original elements.

The ideal relative norm has v_P(c)=r sum_{Q|P} v_Q(b). Since r is odd, P divides Z iff the number of primes Q|P dividing Y is odd. In particular k_B=k_C+2t for some integer t>=0; k_C<=k_B. Write r=2u+1. The difference in (1) is exactly

    v_p(J_dir)-v_p(J_rel)
      =2 f² k_A [u k_C+(2u+1)t] >= 0.                        (2)

At q both indices are units. Hence J_dir/J_rel=W² with W an integer, and (2) gives its valuation exactly. This removes the even excess caused by pairs of odd primes falling in the same relative fibre, as well as the odd relative residue-degree multiplier. The conclusion is an equality of rational squareclasses, not just an inclusion of support.

Finally v_p(U) mod 2 = f k_A mod 2, v_p(V) mod 2 = g k_B mod 2 = f k_C mod 2. By (1), v_p(J_rel) mod 2 equals 1 iff BOTH norm valuations are odd. The same holds for J_dir by (2). This proves the gcd identity, including completely split and nonsplit primes (indeed even residue degrees contribute no odd rational valuation). No splitting, bounded p, GRH, or global squareness assumption is needed.

In particular, if UV is square and D=sf(U)=sf(V), then sf(J_dir)=sf(J_rel)=D. The exact odd support is not rad(J_dir) or rad(J_rel); an even valuation of either index contributes nothing. A nonzero common support with even norm valuations cannot be treated as a rational odd-valuation collision.

## 3. Relation to the existing indices and global budgets

For every sigma, sigma(X) contains (sigma(a)), and Y contains (b). Thus the direct sum ideal contains (sigma(a),b), and its norm divides the norm of that original common-zero ideal. By product over sigma, J_dir divides H0 of #369 (q-stripping has no effect since all actual values are q-units). From its trace excess factorization H0|I0. The linear trace version also has this divisibility. Independently, J_rel divides the product (NOT necessarily the lcm) of the matching indices C_sigma of #366. If M=lcm C_sigma, each p|sf(J_rel) occurs in some C_sigma, and p^f|M. These assertions do not identify any of the raw indices with a squarefree kernel.

For a common odd prime, the existing #253/#305 exclusion gives ord_q(p)=ord_(q²)(p)=f odd; thus g=f. If D_b denotes the product of common odd primes with f=b, then D_b^(b²)|J_rel|J_dir|H0|I0. This reproduces the weighted lower bound already implicit in #359/#369/#370, not a claim of a new exponent. The new refinement is the exact square quotient and elimination of even ideal layers. Under global cancellation, combine the index with #340 content constraints for b>1 and with #370 relative-power indices; neither can be asserted to bound J_rel itself unless the relevant all-depth divisibility has been checked. The squarefree D and the weighted divisor above satisfy those existing bounds.

The relative parity index still requires access to the odd prime-ideal parts (not just raw HNF and a norm). This is a structural theorem, not a faster unconditional integer factorization algorithm. In particular (2) gives a precise amount of cancellation under compression, but no uniform O(q) bound on the surviving odd mass. D=1 gives both parity indices square, not a contradiction.

## 4. Unconditional individual-factor nontriviality on a second 3-adic band family

A separate explicit application of the established leading-band method (#283/#301): if q>=5, q=2 mod 3, and 2*3^e <= q² < 3*3^e for some e>=1, then the actual U and V satisfy

    U = V = q (mod 3).

Indeed with t=L/3^e a 3-unit the leading terms of A modulo 3 are t*(X^(3^e) + (1/2)X^(2*3^e)) = t*(X(1-X))^(3^e) over F_3. For d=q,q², the norm of X is 1, the norm of 1-X equals Phi_d(1)=q, and t to the even degree phi(d) is 1 in F_3. Raising to 3^e preserves residues. Both actual norms are 2 mod 3, hence neither is a rational square; this excludes D=1 for this family under UV square, but the product itself is 1 mod 3.

In fact if global cancellation holds, D=2 mod 3 and therefore at least one common odd prime p=2 mod 3 exists. It is not 3 or q. It is also odd, since reduction at 2 is a nonzero monomial at the unique largest 2-power denominator, making both actual norms odd. It has the exact odd support and weighted divisibility of sections 2–3. The character (-3/p) is negative there, so #367's negative-character twist can also be applied to this restricted support. The index J_rel is a 3-unit and is 2 mod 3 under cancellation. The analogous statement for J_dir follows from the square quotient. This is a necessary sign certificate, not proof that it fails uniformly.

There are infinitely many hard-quarter primes satisfying the family: irrationality of log_2(3) gives infinitely many e and k with (5/2)*3^e / 2^k in (1.60,1.65). The interval [0.99*(5/2)*3^e,1.01*(5/2)*3^e] lies within both the third dyadic quarter and the second 3-adic band. Its square-root interval has fixed positive relative length, so the classical PNT in the fixed reduced progression 5 mod 6 provides a prime q there for all sufficiently large such e. This is an elementary specialization of #301's band argument at 13, not a claim of priority or new solved degrees. For example q=41, n=1681, e=6 satisfies the hypotheses.

## 5. Checks, limitations and handoff

Hosted V8 replay of the committed deterministic checker: 26676 cyclic synthetic parity arrays, 19392 strict direct/relative valuation reductions. It checks (1), (2)'s even nonnegative difference and exact odd/odd parity. Local Python/SymPy independent exact actual resultant controls q=3,5,7 give bit lengths (22,68), (138,693), (427,2998), gcd(U,V)=1 in each case; these are already known, and do not demonstrate a positive actual odd/odd collision. No new finite degree coverage. Lean 4.36.0 now compiles `Yamamura.Research.PrimeSquareParityRelativeCollision`: kernel-checked direct/relative valuation equality, reduction inequality, synchronized parity, relative parity factorization, exact hard dimensions, and replay dimensions. Odd ideal parts, relative ideal norms, decomposition counting, exact common-zero indices, squarefree kernel equality, square quotient integrality, second 3-adic band norm residues, and resultant/critical-product bridges remain unformalized. Local verification: PASS hosted V8 checker (26,676 cyclic synthetic parity arrays; 19,392 strict direct/relative reductions); PASS Python/SymPy exact resultant controls q=3,5,7; PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. The Lean file remains an arithmetic core, not the algebraic number theory proof. Draft per AGENTS.md. Target/Result/graph/STATUS/route/workflow/verifier unchanged. Focused full notes #301/#366/#369/#370 reviewed; requested and adjacent PR descriptions reviewed, not a complete line-by-line audit of every branch.

Remaining mathematical obligations: bound the true surviving odd mass uniformly (or force a private odd valuation), including above-degree split primes; exclude D=1 outside the explicit individual-factor families; and obtain a universal contradiction without RH/GRH. The conditional lower bound of #301 cannot be used unconditionally. The new theorem neither proves nor refutes Yamamura. First formal goal: compile the arithmetic core, then formalize odd ideal parts, prime-ideal relative norm, extension and decomposition group counting. Next commands:

    node Yamamura/Research/check_prime_square_parity_relative_collision.js
    lake exe cache get
    lake env lean Yamamura/Research/PrimeSquareParityRelativeCollision.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.PrimeSquareParityRelativeCollision` now compiles under Lean 4.36 and is kernel-checked: the direct-to-relative decomposition `f(f(2u+1))kA(kC+2t) = f²kA·kC + 2f²kA(ukC+(2u+1)t)` (exact even nonnegative excess), the relative index bound, and parity preservation `J_dir%2 = J_rel%2`. Registered as graph node `parity-relative-collision-input`. Odd ideal parts, relative ideal norms, and decomposition counting remain unformalized.
