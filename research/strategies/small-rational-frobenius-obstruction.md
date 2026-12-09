# Small rational relations in a singular Frobenius subgroup

Refs #1 (target/exploration), #2/#151 (normalized resultant), #75/#138/#154/#160 (singular support), #180 (diagonal Frobenius resultants in a different setting). Primary role: mathematical research. Candidate, not Lean-verified. No Target, Result, route or graph change.

## General theorem candidate

Let m>=2, p>m prime, d>1 an odd integer coprime to p, and let z in an algebraic closure of F_p have exact order d. Put h_m(X)=sum_{j=1}^m X^(j-1)/j, L=lcm(1,...,m), and factor L h_m over Z as c product_i Q_i^e_i with distinct primitive irreducible Q_i, positive leading coefficients A_i and degrees t_i.

For coprime positive integers a>b with gcd(ab,d)=1 define

    C_(m,a,b) = product_i |Res(Q_i(X^a),Q_i(X^b))|.

Then C is a positive integer. If h_m(z)=0 and a/b belongs to the subgroup <p> of (Z/dZ)^*, then p divides C_(m,a,b). In particular,

    log_2 C_(m,a,b) <= (a+b)(m-1)(2m+2(m-1)).

This is a diagonal relation certificate: ratios can have arbitrary multiplicative order, including odd orders, and need not arise from a norm-one prime suborbit. No restriction gcd(d,p-1)=1 is imposed.

### Proof

The Enestrom-Kakeya bounds for h_m are m/(m-1) <= |alpha| <= 2 for every complex root alpha, since the consecutive coefficient ratios are (j+1)/j. In particular every conjugate of every root has modulus strictly greater than 1.

Suppose Q_i(X^a) and Q_i(X^b) have a common complex root t. It is nonzero since Q_i has nonzero constant term. Alpha=t^a and beta=t^b are conjugates over Q because they are roots of the same irreducible factor Q_i. In the splitting field K of Q_i, alpha^b=beta^a, while the absolute field norms of alpha and beta are equal and strictly greater than 1 (all conjugates have modulus >1). Taking absolute norms contradicts a>b. Thus each integer resultant is nonzero. This argument does not assume irreducibility of h_m or of the composed polynomials.

For the modular implication, p>m implies all denominators, the content c, and the leading coefficients A_i are p-units: their product with multiplicities equals the leading coefficient L/m. A singular z is therefore a root of some reduction Q_i. Write a/b=p^j mod d; w=z^(p^j) is another root of that very same Q_i by Frobenius, and w^b=z^a. Choose integers u,v with bu+av=1 and put t=z^u w^v. Then t^b=z, t^a=w; t is a common root of the reductions of Q_i(X^b), Q_i(X^a). Consequently p divides the corresponding integral resultant and hence C. All inverses exist because z,w are nonzero. The argument does not depend on the choice of root or field extension.

For the height bound, sum of absolute coefficients of Q_i is at most A_i product_alpha (1+|alpha|) <= A_i 3^t_i. Composition with a power leaves that sum unchanged. The Sylvester determinant has (a+b)t_i rows, each of Euclidean norm at most A_i 3^t_i. Hadamard gives

    log_2 |Res| <= (a+b)t_i(log_2 A_i + t_i log_2 3).

Sum over distinct factors; sum t_i <= m-1, product A_i <= L/m, and L <= 4^m (standard elementary lcm bound, see #180). Thus the displayed inequality follows.

### Two consequences

1. If 2 belongs to <p> and p>2^[3(m-1)(4m-2)], there is no singular root of exact order d. This holds even for odd Frobenius orders, giving a uniform growing m of order sqrt(log p) in that setting.
2. For any K>=2 with p>2^[2K(m-1)(4m-2)], the distinct positive integers <=K that are units modulo d must represent distinct cosets of <p> whenever a singular root exists. Indeed equal cosets give a ratio in <p>; divide numerator and denominator by their gcd and apply the theorem. Thus index[(Z/dZ)^*:<p>] >= #{a<=K:gcd(a,d)=1}. This is an additional necessary condition, to be combined with degree bounds, not a sufficient singularity criterion.

## Complete finite band classification under 2 in <p>

For every 2<=m<=18, every prime p>m (no imposed upper bound), and every odd d>1 coprime to p, assume 2 belongs to <p> mod d. A singular root exists exactly in these three triples, with the indicated Frobenius degree and number of roots of exact order d:

    (m,p,d,f,count)
    (5,11,3,2,2)
    (10,11,3,2,2)
    (18,47,3,2,2)

In particular there are no singular roots of odd Frobenius degree in this range under the subgroup hypothesis.

Finite certificate construction: p divides gcd(C_(m,2,1), C_(m,4,1)); factor these gcds, checking exact product and primality of every factor by trial division. For each candidate p>m, f=ord_d(p)<=m-1 because a root has minimal polynomial degree f dividing a polynomial of degree m-1 in the sense f<=degree. Since 2 belongs to <p>, d divides 2^f-1, so the search over d is finite as well. The script enumerates divisors for all f=1,...,m-1, filters exact order and the subgroup condition, and counts primitive d-th roots via

    sum_{e|d} mu(d/e) deg gcd(h_m, X^e-1).

This formula counts distinct roots: p does not divide d, so X^e-1 is separable; Mobius inversion selects exact order d. Modular powering reduces X^e-1 modulo h_m before the gcd. The finite classification is conditional on the general theorem, not merely a small-p experiment.

## Link to discriminant and independent control

For odd n=1 mod 4, p>m, p not dividing n, p^e<=n<p^(e+1), m=floor(n/p^e), let H_m=X h_m and G_n=1+...+X^(n-1). The usual normalized resultant gives the local square class of disc(F_n) as [n Res(G_n,H_m)] whenever the resultant is a unit: p^e F_n reduces to H_m(X)^(p^e), and the p-adic normalization exponent e(n-1) is even. Every zero of G_n has exact order d>1 dividing n; the present theorem filters such singular roots. A nonsingular value alone does not imply a negative quadratic character.

Explicit control n=961=31^2, p=97, e=1, m=9. ord_31(97)=5, 2 belongs to <97> mod31, and C_(9,2,1)=96 mod97, ruling out order-31 roots (odd Frobenius degree, ordinary degree bound not enough). The order mod961 is greater than 8, eliminating order-961 roots by degree. Independently the exact finite-field resultant Res(G_961,H_9)=80 mod97 and (961*80)^48=-1 mod97. This is a genuine local witness but not claimed as new finite coverage compared with other PRs.

## Verification and remaining obligation

Python 3.13.5 / SymPy 1.14.0. Exact local run of the transcribed script: 85 integer certificates, 5064 finite modular checks (4810 nonlinear), 9470 ratio checks, 4771 exclusions, 17 actual singular controls; complete subgroup classification with 30 prime-band pairs and 116 exact order checks; direct prime-square resultant control. Runtime 1.92s, peak RSS 131400 KiB. Replay:

    python3 Yamamura/Research/check_small_rational_frobenius.py

Lean/lake not installed; cache, repository unit tests and scripts/verify.py NOT RUN. First unresolved formal goal: prove that two conjugate roots of an irreducible polynomial whose complex roots all have modulus >1 have equal absolute field norm >1, and hence cannot satisfy alpha^b=beta^a for a>b. Then formalize Bezout construction of a common root and resultant reduction, followed by the finite certificates. Next commands:

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No formal or linked declarations are claimed. Remaining mathematical bottleneck: for arbitrary residual square degree, find an admissible prime where the full normalized resultant has negative character or odd valuation. The support exclusion does not supply this sign, and the three positive controls show the subgroup condition by itself is insufficient for general nonsingularity. The target remains open.
