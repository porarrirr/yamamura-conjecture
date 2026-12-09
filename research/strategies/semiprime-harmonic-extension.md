# Four additional complete prime-cofactor families by oriented harmonic certificates

Primary role: mathematical research; orbit valuation parity arithmetic is Lean verified, while wild-fiber valuation integrality is not; #1, graph node target (exploration). Extends #125, with the even-orbit insight in #113/#116/#118/#121. No graph, target or selected-route change. Candidate proof, not Lean-verified. The script is independently runnable from main and does not import unmerged PRs.

## Claim

For every prime q and each p in {103,107,151,179}, Gal(F_(pq)/Q) is S_(pq), using published alternating containment and the discriminant formula. Also, for these four fixed p, every n=m p^a with odd m, p not dividing m, odd positive a, and ord_r(p) even for every prime r dividing m satisfies the conjecture. This includes arbitrary composite cofactors satisfying the order condition; it is not a bound on q or m.

## Mathematical proof of the reduction

Let H_m=sum_(k=1)^m 1/k, G_n=(X^n-1)/(X-1), n odd. Write n=m p^a, h=floor(log_p m) and A=p^(h+a) F_n. Its coefficients are p-integral. The derivative is G_n, and the discriminant formula gives

    v_p(disc F_n) = a - (h+a)(n-1) + v_p(Res(G_n,A)).

Each n-th root is uniquely eta*xi with eta in mu_m and xi in mu_(p^a). In the p-adic splitting field the tame field K=Q_p(mu_m) is unramified. For each eta!=1, the full wild fiber product B_eta=Res_X(X^(p^a)-1,A(eta X)) lies in K and has integer valuation. It is nonzero by separability of the published irreducible F_n. The Frobenius orbit of eta of exact order d has length ord_d(p); the valuations of its B_eta are equal. Thus every even orbit contributes an even integer to the valuation. When ord_r(p) is even for every prime r|m, all nonidentity orbit lengths are even, since ord_d(p) is a multiple of ord_r(p) for any r|d. This does not require nonsingularity at the nonidentity roots.

For a=1, at xi in mu_p, regroup by the index modulo p:

    A(xi)=p^h(H_m+p)+p^(h+1) S(xi),
    S(X)=sum_(r=1)^(p-1) X^r sum_(b=0)^(m-1) 1/(bp+r).

S(1)=0 mod p, S'(1)=-m mod p !=0. At xi!=1, v_p(xi-1)=1/(p-1); in the Taylor expansion of S the linear term is the unique minimum, giving v_p(S(xi))=1/(p-1). The two summands in A cannot cancel because one has integer valuation and the other noninteger. Summing over p-1 nonidentity xi gives parity 0 when v_p(H_m+p)<=1 and parity 1 otherwise. Consequently

    v_p(disc F_(mp)) = 1 + [v_p(H_m+p)>=2] mod 2

under the stated even-orbit hypothesis.

For a>=2, the terms of A(xi) indexed by multiples of p^a give p^h H_m. The constant has valuation h+a>=h+2, and the terms indexed by numbers of p-valuation <=a-2 have valuation >=h+2. The remaining layer is p^(h+1) times the sum over indices j<=mp prime to p of xi^(p^(a-1)j)/j. Its residue is m*sum_(r=1)^(p-1) 1/r=0, since the reductions of all p-power roots are 1. Therefore v_p(A(xi)-p^h H_m)>h+1 for every xi. If v_p(H_m)<=1, each nonidentity identity-fiber term has exact valuation h+v_p(H_m), and their product has even valuation because p^a-1 is even. The full discriminant valuation is then odd whenever a is odd.

If p,q are distinct primes both 3 mod 4, quadratic reciprocity gives exactly one of (p/q),(q/p) equal to -1, so exactly that orientation has an even tame orbit length by Euler's criterion. For any fixed p in the list, q=2 or q=1 mod4 is covered by the published non-1-mod-4 cases. The q=p case is checked separately below.

## Exact finite certificates

For p fixed, enumerate the positive harmonic valuation tree J_p={m>=1:v_p(H_m)>=1}. If U(N) sums reciprocal p-units up to N, H_(pb+r)=H_b/p+U(pb+r) and U(pb+r)=H_r mod p for 0<=r<p. A child of a positive node b belongs precisely when H_b/p+H_r=0 mod p, and no child of a nonpositive node b>=1 can be positive. The roots are all 1<=b<p with H_b=0 mod p. Thus reaching an empty generation proves exhaustion over ALL integers, not just those below some cutoff.

The modular evaluator uses h=floor(log_p N) and the identity

    p^h H_N=sum_(j=0)^h p^(h-j) U(floor(N/p^j)).

For N=Bp+r, expand each (bp+s)^(-1) as the finite geometric series modulo p^K, summing complete blocks and the partial block. Power sums follow from telescoping (b+1)^(j+1)-b^(j+1). All arithmetic is integer and rational exact. We compute p^h H_m modulo p^(h+2), then divide by p^h at positive nodes. No positive p-free m=3 mod4 has residue 0 or -p mod p^2 in any of these complete trees.

| p | positive nodes | nonempty generations |
|---:|---:|---:|
|103|63|13|
|107|3|2|
|151|7|3|
|179|3|2|

For reverse orientation (q/p)=-1, the only possible failure requires q dividing the reduced numerator N of H_p=N/D, and q^2 dividing N+qD. The checker supplies a complete factor list of N and certifies each prime deterministically by small trial division or recursive partial-factor Pocklington certificates. For each large n, F divides n-1, F>sqrt(n), its prime factors are certified, a^(n-1)=1 mod n, and gcd(a^((n-1)/r)-1,n)=1 for every prime r|F. For any prime divisor l of n the order of a modulo l is a multiple of F, forcing l>=F+1>sqrt(n). Thus n is prime, independently of the discovery factorization heuristic. There is exactly one oriented candidate for each p:

|p|q|(N+qD) mod q^2|
|---:|---:|---:|
|103|140296767067462385248181758419325329763|10393003158068590334839469475515145509484871801213433106930763771443562429927|
|107|3110651|398353077711|
|151|3615743|350300413326|
|179|5355107|1191961136488|

All residues are nonzero. This closes both orientations for distinct prime factors. For composite m=3 mod4 the absence of the two residues in the complete tree yields v_p(H_m)<=1 and v_p(H_m+p)<=1 (the latter when a=1), so the odd-exponent assertion follows. If m=1 mod4, n=3 mod4 and the published result already applies.

For q=p let n=p^2. An auxiliary prime l>3, l not dividing n, Q=l^e with 2Q<=n<3Q and e>=1 gives QF_n = X^Q+X^(2Q)/2 mod l. Frobenius permutes the n-th roots; multiplying over nonidentity roots gives resultant (2^n+1)/(3*2^(n-1)). Since n is odd and 1 mod4, the discriminant squareclass reduces to u=n(2^n+1)/3 mod l (the omitted factors are squares). The following nonzero nonresidues certify the equal-prime case:

|p|l|Q|u|
|---:|---:|---:|---:|
|103|61|3721|7|
|107|71|5041|31|
|151|89|7921|59|
|179|23|12167|20|

## Unclosed case p=83 and limitations

The same exact tree evaluated at p=83 to 30 nonempty generations visits 372 nodes, leaving 26 at the next generation. No complete exhaustion is claimed; this is a precise computational obstruction to applying the finite-tree certificate at that scope, not a counterexample to the parity formula or Yamamura. Among the visited nodes there are two p-free m=3 mod4 with H_m=-p mod p^2; their residues modulo 83 are 18 and 16. To address the unclosed frontier, combine #123's split-prime filter for the reverse harmonic norm with a certified factorization or an independent local witness for the remaining eligible primes, rather than assuming the tree terminates. Primes 127,167 also did not close within depth 30 in exploratory runs. No claim for them or incomplete factor certificates at 131,139,163,191,199.

## Verification and handoff

Python 3.13.5, standard library only, exact script ran in 2.04 s and 99480 KiB peak RSS: 76 positive nodes exhausted, 1620 independent direct scaled harmonic comparisons, 4 complete numerator factorizations, 97 certified primes including leaves and auxiliary primes, 4 square witnesses, and partial p=83 frontier. No probable-prime oracle in replay. SymPy was used for discovery only.

    python3 Yamamura/Research/check_semiprime_extension.py

Lean/lake/elan unavailable. Cache, repository unit tests and verify.py NOT RUN. First unresolved formal goal: construct the whole-wild-fiber valuation and Frobenius parity lemma (shared with #113/#116/#125), then formalize the identity fiber and finite harmonic tree recurrence and certified primality. The main remaining mathematical obligation is a pointwise witness for arbitrary degrees, including general odd squares and semiprimes outside the fixed multipliers. No full conjecture resolution and no graph promotion.

    lake exe cache get
    python3 Yamamura/Research/check_semiprime_extension.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

References: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, equations (2),(6), Theorem 1; #125 for the oriented criterion and original nine multipliers; #123 for the prospective split-prime approach. No claim of literature priority.
