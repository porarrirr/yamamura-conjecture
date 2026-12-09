# Sparse mixed-radix Frobenius subsets for composite root orders

Refs #1 (target/exploration), #138, #153. Primary role: mathematical research. Candidate, not Lean checked.

## Claim

Let p be prime, p>m>=2, h>1 odd, p coprime to h. Set d=ord_h(p). Suppose b_l=ord_l(p)>1 for every prime l|h. For each l choose any prime r_l|b_l and put t_l=v_(r_l)(b_l). Let D be the set of distinct pairs (r_l,t_l). For (r,t) in D put k_(r,t)=d/r^(v_r(d)-t+1). Set R=product_(r,t in D) r and
S={sum_(r,t in D) a_(r,t) k_(r,t) mod d : 0<=a_(r,t)<r}.
Then |S|=R, R|d, and sum_(i in S) p^i=0 mod h. If alpha is a primitive hth root over F_p, the distinct roots alpha^(p^i) for i in S have product one. The construction need not be a subgroup or coset.

Proof. For each r, project an index sum modulo r^v_r(d). Terms from other primes vanish. The steps for r are units times r^(t-1), at distinct digit positions t. If two sums agree, take the least position t where their digits differ; its coefficient is a nonzero integer strictly between -r and r, so the difference cannot vanish modulo r^t. Thus the choices are injective; R|d follows by counting the distinct positions for each r. For l^a||h, choose its designated (r,t). Because r divides l-1 it differs from l; the reduction kernel of units mod l^a to units mod l is an l-group, so v_r(ord_(l^a)(p))=t. Hence p^k has exact order r modulo l and modulo l^a (all other prime-power factors of ord_(l^a)(p) divide k). Therefore (1+p^k+...+p^((r-1)k))=0 modulo l^a, by the geometric identity and invertibility of p^k-1. The sum over S is the product of these geometric sums modulo h; each l^a divides the factor assigned to l. CRT finishes.

Example h=85,p=173: local orders 4 and 16, d=16, R=4, steps 2 and 8. S={0,2,8,10}, eight distinct translates. The smallest subgroup of the orbit with product one has size 8: a subgroup of size at most 4 has step divisible by 4 and acts trivially modulo 5, so the sum is its size, nonzero mod 5; the size-8 subgroup has step 2 and the geometric sums vanish modulo both 5 and 17. Thus the mixed-digit subset can be strictly smaller than all subgroup certificates.

## Weighted integral obstruction

Let P=L H_m/X, L=lcm(1,...,m), H_m=sum X^j/j (j=1..m), s=m-1, A=L/m. For R<=s define W=A^C prod_(|I|=R)(1-prod_(i in I) z_i), where z_i are complex roots of P counted with multiplicity, B=binom(s,R), C=binom(s-1,R-1). As in #138, W is a nonzero integer with |W|<=2^B L^C: the symmetric expression has coordinatewise degree C, hence denominators divide A^C by the elementary-symmetric leading-monomial argument, and every root has modulus >1 by the decreasing-coefficients Enestrom argument. If R>s singularity is impossible by degree.

If P modulo p contains an irreducible factor with root order h as above, then
v_p(W) >= |{S+j:j in Z/d}| >= d/R.
Indeed multiplication by X on F_p[X]/(P) has independent eigenvectors over the algebraic closure for distinct eigenvalues alpha^(p^i), regardless of multiplicities of P. Each translated subset yields a different wedge basis eigenvector of exterior power R with eigenvalue one. The stabilizer of S acts freely on S by translation, so its size divides R. Thus I minus the exterior power has nullity at least d/R. Lift the companion matrix over Z_(p) (A is a unit), so its determinant is W/A^C; rank deficiency mod p gives the valuation bound by elementary row/column reduction over Z_(p). Different irreducible factors of the same or different orders giving the same R have disjoint sets of eigenvalues, so their independent wedge vectors contribute additively. In particular, for each such orbit,
(d/R) log_2 p <= B+C log_2 L <= B+2m C.
This strengthens the single divisibility certificate, including the prime-power special case R=r. No separability assumption on P itself is needed.

## Application

For odd n, leading q=p^e, m=floor(n/q), p not dividing n, the normalized resultant is singular precisely when H_m and G_n have a common root, by the coefficient reduction in #138. Such roots have order h|n, h>1. Suppose every prime l|n has even ord_l(p), and let k be the number of distinct positive values v_2(ord_l(p)). The construction with r_l=2 gives R=2^j for 1<=j<=k. For any orbit of degree d, either R>m-1 excludes it or
d log_2 p <= R (binom(m-1,R)+2m binom(m-2,R-1)).
For n supported on two odd primes, only R=2 or R=4 is needed, even when local order valuations differ and no prime-order subgroup works simultaneously. This gives a uniform log^(1/4)(p) nonsingularity band (or stronger when the degree d is large); the constant can be taken from the displayed exact inequalities. In particular, if d is comparable to m, the quartic bound becomes cubic after division by d. For arbitrary mixed odd orders the same result holds with any chosen digit cover; minimizing R is a finite weighted set-cover problem.

Limitations: primes p with ord_l(p)=1 for some l|h are not addressed by the product-one construction. Nonsingularity only removes zero normalized resultants, not positive quadratic characters. This does not establish pointwise nonsquareness or solve the target.

## Evidence and handoff

Exact Python 3.13.5 / SymPy 1.14.0 replay: 1256 digit checks, 1050 compressed subsets, 890 mixed local v2 cases, 541 harmonic finite-field gcd controls (0 positive singularities in this scope), five positive synthetic wedge-rank controls including repeated factors. h odd composite with at least two distinct prime factors, h<=350, 3<=p<100, 2<=m<min(p,10), only d<=m-1 for harmonic controls. The h=85,p=173 example checks all eight translates. Finite tests are not the universal proof. Replay python3 Yamamura/Research/check_composite_order_digit_suborbit.py. Lean/lake absent; pinned cache, project unit tests and verifier NOT RUN. First formal goal: injectivity of the mixed-radix sum in ZMod d and CRT geometric-sum cancellation, then the exterior-power rank/valuation lemma. Next command: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No target, route or graph changes.
