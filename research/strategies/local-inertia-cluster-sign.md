# Direct odd inertia via Newton polygons of logarithmic root clusters

Refs #1 (target, exploration), #132/#143 (alternating containment), #117, #148, #227, #147 (unramified Frobenius certificates), #116 (norm-valuation parity), #7 (fixed-prime obstruction). Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541945662. Primary role: mathematical research. This is a prose proof candidate, not a Lean declaration. No selected route or graph changes.

Write F=1+sum_{k=1}^n X^k/k and D=F'=sum_{k=0}^{n-1}X^k. Assume odd n>1 and F separable (published, see #148). Work over Q_p, with valuation v(p)=1 and algebraically closed residue field for the inertia action. Inertia acts on the roots of F through the local splitting field and injects into the global root action after choosing a prime above p. A tame generator below means an element of inertia mapping to a generator of its cyclic prime-to-p quotient in a finite Galois splitting field. Wild inertia is a p-group, hence has even sign when p is odd.

## A. Good coefficient primes: explicit disjoint transpositions

Let p>n be prime. Reduction has degree n. Every repeated residual root a satisfies D(a)=0, hence a^n=1 and a!=1. These roots of D are simple since p does not divide n. Thus every repeated root of F mod p has multiplicity exactly two (p odd). Let zeta be the unique lift of a satisfying zeta^n=1 in the unramified extension, and put t(a)=v(F(zeta)), a positive integer. It is finite by separability. Taylor expansion at zeta has zero linear coefficient, unit quadratic coefficient, and integral higher coefficients. The Newton polygon for the two roots above a has slope -t(a)/2. For even t, after scaling by p^(t/2) the residual quadratic has two simple roots over the algebraic residue field, so inertia fixes both. For odd t, denominator 2 forces a tame ramified quadratic pair, and a tame generator exchanges its two roots. Simple residual roots are fixed by inertia.

Consequently a tame generator acts as exactly the product of disjoint transpositions indexed by a with odd t(a). In particular, if gcd(F mod p,D mod p) has degree one and the critical value is nonzero modulo p^2, the generator is a **single transposition**, not just a permutation of unknown odd sign. More generally, for each irreducible factor of the gcd, t is constant on its Frobenius orbit and its contribution is its degree times t modulo 2. This handles cancellation across all repeated roots without evaluating the discriminant.

## B. Bad coefficient primes p>sqrt(n): tame sign of wild clusters

Let p>=5, p<=n<p^2, p not dividing n. Set m=floor(n/p), r=n-mp, A=pF, H_m=X+X^2/2+...+X^m/m in F_p[X]. Then 1<=r<p and 1<=m<p. Reduction A=H_m^p. Assume H_m is squarefree. There are m residue clusters of p integral roots each, one for each root a of H_m. Hensel factorization over a sufficiently large unramified extension, or Newton polygon/root-counting, supplies exactly p roots above each a. The r remaining roots have valuation -1/r: in the reciprocal polynomial X^n A(1/X), the initial segment is (0,1) to (r,0), all intervening coefficients of valuation >=1. This gives a tame transitive orbit of size r over the maximal unramified field; a tame generator is an r-cycle on it (including r=1). Indeed the slope denominator forces degree at least r and the orbit has exactly r roots; the degree-r extension is tame because p does not divide r.

Call a singular when D(a)=0, equivalently a!=1 and a^n=1. Lift singular a to its n-th root of unity zeta in the unramified extension and put t(a)=v(A(zeta))>=1. It is finite. All other a are ordinary, including a=0 and, if present, a=1.

### B1. Ordinary cluster

Take a root alpha above ordinary a. In A(alpha+Y) the linear coefficient pD(alpha) has valuation 1; all coefficients for 1<=k<p are divisible by p, and the coefficient of Y^p is a unit because H_m is squarefree. All higher coefficients are integral. The segment from (1,1) to (p,0) has slope -1/(p-1) with all intermediate points strictly above it. Hence for every other root beta in the same cluster, v(beta-alpha)=1/(p-1). This applies about each root.

Take a nonzero difference delta of this valuation. By dividing the two leading terms at that slope, the normalized differences (beta-alpha)/delta reduce to the p distinct elements of F_p: the residual equation is T^p-T=0, since delta itself is a difference. Thus the cluster has an affine F_p labeling. Inertia acts by affine transformations; the multiplier of sigma is the residue of sigma(delta)/delta, and its translation is the residue of (sigma(alpha)-alpha)/delta. A translation is even and multiplication by c has sign c^((p-1)/2) (e.g. use the cyclic group F_p^*, or Zolotarev).

Let e_L=p^w e_t be the ramification index of the finite Galois splitting field, and theta the tame character on a uniformizer, with image the roots of unity of order e_t in the residue field. For any nonzero delta, the residue of sigma(delta)/delta is theta(sigma)^(e_L v(delta)), since inertia fixes the residue of units. The ordinary cluster a=0 ensures p-1 divides e_t. For a tame generator the multiplier here is a primitive (p-1)-th root, as e_L/(p-1)=p^w e_t/(p-1). Thus its sign on every ordinary p-cluster is -1.

### B2. Singular cluster at depth one

If t(a)=1, expansion at zeta gives p roots with v(alpha-zeta)=1/p: constant valuation 1, coefficients k<p divisible by p, coefficient k=p a unit. Since D has a simple root at zeta, v(D(alpha))=1/p. At alpha the coefficient of Y is pD(alpha) with valuation 1+1/p; intermediate coefficients 2<=k<p have valuation >=1. The line from (1,1+1/p) to (p,0) lies strictly below these points: at k=2 its height is 1-2/(p(p-1)). Thus all pairwise differences within the cluster have valuation (p+1)/(p(p-1)). Again the scaled difference residues give an affine F_p labeling. Now the tame multiplier is theta^(e_L(p+1)/(p(p-1))); since p|e_L by the first slope and p-1|e_t, it is a square in F_p^*. In detail, its exponent relative to a primitive (p-1)-th root is p^(w-1)(p+1), even. Hence a tame generator is **even** on this cluster, in contrast to B1.

### B3. Deeper singular cluster

If t(a)>=2, Taylor expansion at zeta has constant valuation t, zero linear coefficient, quadratic coefficient pD'(zeta)/2 of valuation 1, coefficients up to p-1 divisible by p, and coefficient at p a unit. The initial segments (0,t),(2,1),(p,0) are strict because p>=5. The cluster splits into a pair of valuation (t-1)/2 and p-2 roots of valuation 1/(p-2). The latter form a transitive tame orbit over the maximal unramified field (as for r above), and an odd-length cycle has even sign. The pair is exchanged by a tame generator iff t-1 is odd: for a half-integral slope its denominator forces tame quadratic ramification, while for an integer slope its scaled initial quadratic has two simple roots over the algebraic residue field and inertia fixes both. Thus the cluster sign is (-1)^(t-1), also valid at t=1 by B2.

### B4. Cancellation theorem

The sign of a tame generator on the complete root set is
  (-1)^(m+r-1 + sum_singular t(a)) = (-1)^(sum_singular t(a)),
because n=mp+r is odd and p is odd. This is an exact inertia statement: wild inertia has trivial sign, so inertia contains an odd element iff the displayed sum is odd. All ordinary wild clusters and the infinity orbit cancel in total. Only singular clusters can obstruct the cancellation, and even-degree Frobenius orbits always cancel because t(a) is invariant on each orbit.

No determinant or discriminant square-class identity is used. In particular, at an odd square n=s^2 the assumption p not dividing n is automatic for p>s. If the singular gcd J=gcd(H_m, D mod p) has degree one and v(pF(zeta))=1, then the tame generator is an odd permutation. More generally odd-degree singular factors with odd t contribute exactly one each. Non-simple H_m and p<=sqrt(n) are outside B.

## C. Global sufficiency and limits

For any finite splitting field L/Q, let G be its faithful root action, and consider the sign homomorphism. If sign is nontrivial but every finite-prime inertia subgroup lies in its kernel, the fixed field of the kernel is a nontrivial quadratic field unramified at every finite prime. No such field exists (e.g. the quadratic field discriminant formula, or Minkowski). Therefore G contains an odd element iff some finite inertia subgroup contains an odd element. This argument uses no square-residue computation for F. With the alternating containment from #132/#143 (published theorem; those PRs are unmerged), one such inertia element proves G=S_n. The good-prime formula A and the simple first-exponent formula B thus give structural routes to the full target, but existence of a prime satisfying either formula with odd parity for every residual degree is not proved. Merely finding a singular root is insufficient; parity of its depth and of all other clusters matters. A single fixed finite prime set cannot suffice (#7). Ordinary clusters in B cannot give odd inertia even though their decomposition group can contain odd Frobenius lifts; this is a genuine obstruction to a nonsingular first-level Newton-polygon-only proof.

For good reduction at p>n with no repeated root, the Frobenius permutation has cycles with lengths equal to irreducible-factor degrees. Its sign is (-1)^(n-number_of_factors), and raising it to the lcm of its odd cycle lengths isolates its even-length cycles (not necessarily a single transposition). This is another sufficient criterion, but Chebotarev alone is circular for proving existence of an odd Frobenius element.

## D. Exact examples in the hard dyadic quarter

All four certificates use n odd square and b=floor(4*n/2^floor(log2(n)))=6. The following values are residues of F(zeta) for p>n, and pF(zeta) otherwise, modulo p^2, where zeta is computed modulo p^2 by the unique Hensel lift of a:

| n | p | m (B) | unique singular a | zeta mod p^2 | critical value mod p^2 |
|---|---:|---:|---:|---:|---:|
|49|88725463|A|63470053|1798625791568083|440520415462129|
|441|43|10|13|1561|1462|
|441|103|4|46|3445|4841|
|441|127|3|17|11447|3175|

Each critical value is a nonzero multiple of p modulo p^2. For the first row gcd(F mod p,D mod p) is linear, so an actual single transposition exists in the local inertia group. The other rows have squarefree H_m and exactly one singular residue, hence odd tame inertia by B4. These are independent structural certificates, not claims of newly covered degrees relative to earlier nonsquare-discriminant searches. The large prime in A was found by partial factorization of the normalized critical resultant for n=49; the certificate itself uses only trial division, modular polynomial gcd, and evaluation at the Hensel lift. The two approaches complement each other: no eligible depth-one rational singular B witness was found for n=49 in the exploratory scan of primes 7<p<49, whereas A succeeds.

Replay: python3 Yamamura/Research/check_local_inertia_clusters.py (Python 3.13.5/SymPy 1.14.0). Local equivalent modular computations for the four rows passed; the committed transcription should also be replayed on checkout. Lean/lake absent; cache, repository tests, and verifier NOT RUN. First formal goal: establish the affine labeling of a p-root cluster with a single linearized residual segment and its tame-character multiplier, including the depth-one singular case. Then formalize the tame two-root criterion, exact cluster parity and the global sign argument. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No assertion of complete proof or formal graph links.
