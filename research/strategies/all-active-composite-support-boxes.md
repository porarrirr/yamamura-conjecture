# All-active support-block witness boxes for arbitrary exponent vectors

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549265259), #96/#151/#202/#235/#253/#256/#260/#267/#283/#284/#300/#306/#315/#319/#320/#323/#338/#340/#341/#342/#348/#358/#365/#367/#368/#369/#370/#371/#372. Primary role: mathematical research. Credit #320 for the exact terminal-support Boolean inversion and antipodal identities, #306 for the Fermat-divisor detector and dyadic windows. The delta is an explicit all-active block sign prescription and simultaneous prime boxes with arbitrarily many independently growing prime factors and arbitrary fixed positive exponents, including a deliberately negative mixed-block contribution for even factor count. This is a corollary of those mechanisms, not a priority claim for the local identities.

## Statement

For every t>=2 and every positive integer vector (a_1,...,a_t), there are a fixed odd detector prime p and fixed reduced prime progressions for the t distinct primes q_i, and infinitely many arbitrarily large boxes of such primes, all of whose tuples give n=prod_i q_i^(2a_i) in the third dyadic quarter and in Band 2 at p, with

* every actual pure prime-power support block having negative p-character;
* for odd t, all mixed support blocks having positive character;
* for even t, exactly one mixed support block (the entire block for a prescribed pair of prime supports) having negative character, all other mixed support blocks positive.

More generally choose any subset J of the t indices. If t+binom(|J|,2) is odd, there are boxes in which every pure block is negative and the negative mixed blocks are exactly the two-element subsets of J. Every actual R_d is a p-unit. Thus the full actual product P_n is a nonsquare in Q_p and Q, and some rational prime ell != p has odd total valuation, even when ell is above n. No collision isolation, independence, bound on prime size, GRH, or bound on t and the a_i is required. The progressions and p depend on the fixed exponent vector, not on a particular tuple in the box. This is not a pointwise theorem for arbitrary n.

## Proof of the exact sign prescription

For odd n let L=lcm(1,...,n), A=L(1+sum X^j/j), R_d=Res(Phi_d,A) for d>1 dividing n. They are positive odd (mod 2 A is a monomial, and complex conjugate pairs give nonnegative real products). At odd square n the discriminant differs from P_n by a rational square. For p>=5 with 2p^e<=n<3p^e, p not dividing n, put z=-2 mod p. The exact reduction A=(L/p^e)*(X+X²/2)^(p^e) mod p implies, if z has odd prime order r not dividing n,
    lambda_p(R_d)=lambda_p(Phi_d(z)),
where lambda is the additive quadratic character and all factors are units. Indeed the monomial norm is 1, phi(d) is even, p^e is odd and the scalar L/p^e is a unit. Thus this is the character of the actual integral norm, not of an auxiliary prime factor.

For p=3 mod 4 define f(u)=lambda_p((z^u-1)/(z-1)) on (Z/rZ)^*. Then f(1)=0 and f(-u)=f(u)+1, since -1 is a nonsquare and z is a square. Put x_i=q_i^(2a_i) mod r. For a nonempty support S the exact block character is (#320)
    C_S=sum_(T subset S) f(prod_(i in T) x_i).
This follows from product_{d|m,d>1} Phi_d(z)=(z^m-1)/(z-1) for each terminal subproduct m of n, then Boolean inversion. All norms are at the same ambient degree n.

Take an element u of order four in (Z/rZ)^* with f(u)=1; one of the two order-four elements in the chosen cyclic subgroup has this property since u^2=-1 and f(-u)=f(u)+1. Set x_i=u for i in J and x_i=-1 otherwise. On the four-element subgroup <u>, f(u^j) has exact values (0,1,1,0). Let T be translation by u and D=1+T. In F2, D²=1+T², D²f=1 and D³f=0. Translation by -1 has difference D². Consequently C_S is negative precisely if S is a singleton or if S has two elements both in J: a singleton u or -1 gives 1; two u shifts give D²f=1; any other two shifts, or three or more shifts, have total D-exponent at least three and vanish. This proves the full sign pattern, including all high mixed-conductor products and exponents, without requiring them to be individually square.

The sum of all block characters is t+binom(|J|,2) mod 2, which by hypothesis is one. Hence lambda_p(P_n)=1. Equivalently if M_n has entries v_ell(R_d) mod 2, and w_ell=lambda_p(ell) for ell !=p and zero at p, then
    w^T M_n 1 = 1.
Only finitely many entries matter. This proves M_n 1 !=0, even if one attempts cancellation at every prime. The all-even case is also excluded for these boxes. For odd t choose J empty; for even t choose any two indices. This avoids the neutral pure-block construction in #306 and the all-neutral terminal patterns in #320.

## Existence of all prescribed progressions and boxes

Choose h >= 3 and h >= 2+max_i v2(2a_i). Put B=2^h and choose any prime divisor r of 2^(B/2)+1. Then ord_r(2)=B, r>=5 and g=2 mod r generates a cyclic B-group. There exists a prime p=3 mod8 dividing (2^r+1)/3: by LTE the quotient is prime to 3, it is 3 mod8, every prime divisor has odd exact order r for -2 and hence is 1 or 3 mod8 (the quadratic character of -2 is +1), so at least one is 3 mod8. Also p != r by Fermat's theorem and p>=11. This is the #306 construction.

The two order-four elements g^(B/4), g^(3B/4) have opposite f-values. Choose the one with f=1. For the desired terminal residue x_i, write x_i=g^b_i with b_i=B/2, B/4, or 3B/4. The congruence 2a_i k_i=b_i mod B is solvable since gcd(2a_i,B) divides B/4. Prescribe q_i=g^k_i mod r. This is a reduced residue class. Neither x_i nor q_i is the identity; no prime-support block is neutral at the singleton level.

For infinitely many e, irrational rotation of log_2 p gives an integer K with (25/16)2^K<2p^e<(13/8)2^K. Irrationality follows from unique prime factorization. The interval I_e=[2p^e,(17/8)p^e] lies strictly inside the third dyadic quarter and inside Band 2 since (17/16)(13/8)=221/128<7/4. Write S_e=sqrt(2p^e). For each i take q_i in [S_e^(1/(t a_i)),(1+delta) S_e^(1/(t a_i))], where delta>0 is fixed and (1+delta)^(2 sum a_i)<17/16. The product of q_i^(2a_i) lies in I_e. The classical prime number theorem in fixed arithmetic progressions guarantees that each interval contains arbitrarily many primes in its prescribed class along these e. To make every tuple distinct even if classes and intervals overlap, partition the ordered choices for each common exponent/class into disjoint smaller intervals of fixed positive relative widths inside the same interval (different exponents have eventually disjoint ranges; different classes already give different primes). Delete the finitely many forbidden primes p,r. This yields arbitrarily large full Cartesian prime boxes, with all factors tending to infinity and no exceptional tuple inside each box.

No unproved simultaneous logarithmic independence or moving-modulus analytic estimate is used.

## Verification and limitations

Standalone local Python 3 / SymPy 1.14.0 checker: PASS, 40,960 Boolean cells, 536 actual factor signs via independent exponent-level Mobius products and 31 independent polynomial modular resultants of the actual leading H_2 (small conductors only). The four exact hard-quarter controls (not new finite coverage claims) are:
* 439569 = (3*13*17)^2, p=11,e=5, all three pure blocks negative;
* 240306144279721 = (53*151*13*149)^2, p=43691,e=3, four pure blocks and pair (53,151) negative;
* 467758028418178125882409 = (53*83*149^3*47)^2, p=43691,e=5, four pure blocks and pair (53,83) negative;
* 7452826251962439049 = (13*47*149*157*191)^2, p=43691,e=4, all five pure blocks negative.
Full giant integer resultants were not evaluated; actual signs follow from the exact Band-2 congruence.

The global remaining obligation is to construct a witness for each prescribed surviving n, rather than construct n with a witness. In particular #323 refutes unrestricted witness inheritance; #338 preserves finite singular rows under inflation; #342 constructs growing-precision escape; #365/#367 refine collision constraints but supply no uniform global contradiction, and #348 controls selected-block characters without guaranteeing complement signs. Our proof explicitly controls the whole complement on the boxes but does not bound these obstructions outside them. The all-even case is excluded on the boxes and not universally (the known #96 dyadic mark independently excludes all-even when 3|n). No change to Target, Result, graph, route, STATUS or verifier.

Lean 4.36.0 now compiles `Yamamura.Research.AllActiveSupportBoxes`: kernel-checked order-four finite difference identities plus exact hard support-box dimensions and replay dimensions. Boolean inversion, analytic simultaneous prime-box existence, cyclotomic support character bridge, actual resultant transfer, and final odd-row extraction remain unformalized. Local verification: PASS exact Python/SymPy checker after Python 3.9 compatibility fix (40,960 Boolean cells, 536 actual factor signs, 31 independent modular resultants, four hard examples including the 24-digit square); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. First remaining formal goal: connect to #320 Boolean inversion and #202 actual band transfer, keeping classical PNT in fixed AP explicit. First mathematical gap: degree-adaptive witness existence outside these boxes, including all-even matrices when 3 does not divide n.

Replay:
    python3 Yamamura/Research/check_all_active_support_boxes.py
    lake exe cache get
    lake env lean Yamamura/Research/AllActiveSupportBoxes.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.AllActiveSupportBoxes` now compiles under Lean 4.36 and is kernel-checked: the finite four-state difference algebra of the order-four character pattern — half-difference constant one, quarter-twice constant one, cross and double differences constant zero. Registered as graph node `all-active-support-input`. The connection to Möbius/CRT boxes, leading-polynomial resultants, and explicit PNT in AP remain unformalized.
