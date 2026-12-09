# Square-degree orbit boundary and primitive-order band obstruction

Primary role: mathematical research. Refs #1 (target/exploration), scope comment 7541957406, #151, #174, #202, #213, #214, #219, #222, #225, #227, #228. Base main: 00c744462ecc6345bdaab4d24841d3acf07b9029. No Target, Result, graph or route change.

## Exact local reduction (prose proof candidate)

Let n=s^2>1 with s odd, p odd prime, q=p^e<=n<pq, e>=1, m=floor(n/q), and H=m sum_{j=1}^m X^(j-1)/j over F_p, monic. Write G_n=sum_{i=0}^{n-1} X^i. All H roots are nonzero. With A=q F_n, the p-integral polynomial reduces to (X H/m)^q by Frobenius. Since F'_n=G_n and lc(F_n)=1/n, disc(F_n)=n q^(-(n-1)) Res(A,G_n) (n=1 mod 4). The scalar is a rational square, INCLUDING when p divides s. Reducing the padded resultant is legitimate because G_n is monic; its root product formula remains valid when the degree of A drops. The factor m^(-q(n-1)) is a square unit, and Res(X,G_n)=1. Hence a nonzero negative character of Res(H,G_n) suffices for a Q_p nonsquare. A nonzero positive character certifies a Q_p square by Hensel. Zero requires valuation work, not a conclusion. This is the local squareclass bridge of #151/#202 in square degrees; the third-band Lucas formula of #174 is the quadratic instance.

Factor H over F_p with multiplicities h_f. For a monic irreducible f other than X-1 and X, choose root a and write d=deg f. If a^n=1 the resultant is singular. For f=X-1 use G_n(1)=n; its factor is a square if p does not divide s, and is singular otherwise. For all other factors let g be the minimal polynomial of a^n and t=d/deg g (a positive integer). Define
  E(f)=chi_p((-1)^deg(f) f(1)).
Then
  chi_p(N_{F_(p^d)/F_p} G_n(a)) = E(f) E(g)^t.
Indeed G_n(a)=(a^n-1)/(a-1), norm of a-1 is (-1)^d f(1), and the norm from the containing field of a^n-1 is the smaller field norm to power t. In particular all degree drops, including even t, are accounted for.

For any such f let f* be its monic reciprocal (root a^-1). E(f*)=E(f) chi_p(f(0)), by taking the norm of a^-1-1=-(a-1)/a. Also chi_p(f*(0))=chi_p(f(0)). Fix one canonical monic representative C of each inversion class {f,f*}; orientation i=0 for C and i=1 for the other polynomial. If f=f* then chi_p(f(0))=1 by the displayed identity. Thus define an integer boundary
  B_C=sum_f h_f ([C(f)=C]+t_f [C(g_f)=C]).
The exact nonsingular character is
  product_C E(C)^(B_C mod 2)
  * product_f chi_p(C(f)(0))^(h_f i_f) chi_p(C(g_f)(0))^(h_f t_f i_g).
This is an orbit-level formula rather than a single simultaneous exponent congruence as in #219/#216. It applies to arbitrary m, repeated factors and ramified n in the nonsingular case. There is no presumption that every orbit maps to itself.

## Closed-boundary cycle lemma (prose proof, additional structure)

Because n is odd, G_n(a^-1)=a^(1-n) G_n(a), so reciprocal orbits have equal quadratic character. Discard even total multiplicities of inversion classes and let S be the set of surviving classes (remove identity as above). Power by n induces a well-defined map T on the ambient nonidentity inversion classes whenever the image is nonidentity. Each source C contributes its own boundary and t_C copies at T(C). Suppose the resultant is nonsingular and the whole boundary is zero mod 2.

Then T maps S bijectively to S and all degrees are preserved. Proof: every vertex of S must have an odd number of incoming edges with odd t, hence at least one such edge. There are only |S| source edges. Therefore each must be an odd-t edge to S and each vertex has exactly one incoming edge. Along each cycle degrees are nonincreasing, so all t=1. Along a cycle chi_p(f(0)) is constant: the new root is a^n up to inversion and conjugacy, degree is unchanged, n is odd, and the norm's character is invariant under these operations.

A cycle of length L has contribution chi_p(f(0)) if a^(n^L) is conjugate to a^-1 with odd inversion orientation, and +1 otherwise. To see this, multiply the preceding norm formula around the cycle. The E terms cancel and only the inversion signs remain. Ambiguous orientation for a self-reciprocal factor has sign +1 and causes no problem.

Now use n=s^2 rather than merely odd n. If r is the order of a, returning to the same class implies gcd(s,r)=1. On ambient classes of order r the map U: a -> a^s is therefore a permutation, and T=U^2. If the U cycle through a has odd length K, the T cycle has length K, and its signed orientation is positive: s^K is congruent to +/-p^j mod r, so s^(2K) is congruent to p^(2j). If K is even, the U cycle splits into two T cycles of length K/2; their signs are equal, since the relation s^K=+/-p^j mod r and the constant-term character are the same on both. Consequently a closed-boundary negative witness requires an even U cycle whose negative T halves occur asymmetrically in S, with odd total parity over such pairs. In particular if S is also U-invariant, the character is +1. This explains a cancellation obstruction specific to square exponents, even with cross-factor transport. This does not assert that all bands have closed boundary or that a negative cycle exists for every n.

## Primitive-order pools and eligibility: an exact no-go

If p is odd and ord_p(2) is r or 2r for odd r, then p=1+2kr with k>=1. Therefore p^e >= 2r+1. A necessary condition to lie in ANY band m>=2 is 2(2r+1)<=n; more generally m(2r+1)^e<=n. If r>n/4 then no such p can lie in any band m>=2, for any e>=1. If p<=n it has band one, where the square-degree unit character is +1; if p>n the band reduction does not apply. The same lower bound holds for any odd base with order r or 2r, by Lagrange. This is independent of how one proves a negative Jacobi sign.

For a signed shift n=tr-c with r odd and c an integer, and primitive p=1+2kr, eligibility at e=1 is EXACTLY
  m(1+2kr)<=tr-c<(m+1)(1+2kr).
At higher e use the corresponding power. This is a finite cofactor constraint, not a Dirichlet theorem: finding any negative primitive prime does not imply finding a negative one among the allowed multipliers k.

Hard-quarter control: n=841=29^2, r=281 prime divides n+2. M=Phi_281(2)=2^281-1, M mod 60=31 and Jacobi(15,M)=-1. Each prime divisor has order 281 (order 1 impossible since 2-1=1), hence p>=563. Since 2^n=2^(-2) mod p, the formal band-two character is chi_p(3(2^n+1))=chi_p(15). At least one factor therefore has negative character, but EVERY factor is excluded from every band m>=2, not just from band two. This is a concrete failure of the restricted large-order pool and not a counterexample to Yamamura or to other witness constructions. No factorization or unproved primality assumption about M is needed. #212 already gives n=841 as a restricted-route obstruction; the present order-size inequality independently explains why the order-281 pool cannot be rescued by changing the leading band.

## Evidence and limitations

The companion Python checker compares the orbit-boundary formula to independent binary geometric-sum evaluation and Euler's criterion in each residue field. Local equivalent run: Python 3.13.5/SymPy 1.14.0, odd 3<=s<=501, odd primes p<50, all admissible leading bands m>=2: 2405 comparisons, 154 singular cases, 563 closed boundaries among nonsingular cases, 19 closed negative characters. No cross-class closed negative example in this range. Hard-quarter examples of the closed criterion: (s,p,e,m)=(57,11,3,2),(223,11,4,3),(227,11,4,3),(233,11,4,3),(237,11,4,3). These are controls, not claimed new degree coverage. Independent exact Jacobi check for the n=841 pool: M%60=31, symbol -1. The square-cycle refinement is a prose argument, not separately computationally replayed; a follow-up local tool call failed with container TransportError. The committed checker is a transcription of the successful initial run, not replayed from a fresh checkout.

Replay: python3 Yamamura/Research/check_square_orbit_boundary.py (SymPy 1.14.0). Lean/lake/elan not installed. Lean/cache/repository tests/verifier NOT RUN. First formal goal: norm of a^n-1 in the subfield generated by a^n, then reciprocal norm identity, boundary counting and the #202 discriminant bridge. Next command: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Main unresolved obligation remains pointwise prime selection: for each third-quarter odd square, produce a prime satisfying both size and negative character (or a singular odd valuation). The boundary decomposition and order exclusion do not supply it. #213 and #222 are finite searches, #228 is an exceptional-count candidate; none permits replacing the quantifier "every degree" by a density statement. Neither fixed finite prime CRT constructions nor deeper dyadic congruences were used to claim coverage. For p>n, direct resultant valuation is still possible but not implied by auxiliary cyclotomic factors; the actual primitive/imprimitive collision obstruction in #73 must be respected. The remaining route is to prove a pointwise selection theorem for nonzero boundary terms or to construct an odd valuation in the actual resultant, not merely in an auxiliary integer.
