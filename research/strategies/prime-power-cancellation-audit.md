# Testing primitive/imprimitive cancellation without factoring huge norms

Refs #1 (exploration, target), #3/#24 (reciprocal trace), #53 (prime-power
support), #62 (collisions for general odd squares), #66 (real norm).
Primary role: refutation research; cyclic autocorrelation symmetry is Lean verified, while trace/determinant certificates are not.

## Exact certificate

Let n=q^a for an odd prime q, a≥2, and m=n/q. Set L=lcm(1,...,n),
A=L F_n, P=Res(Φ_n,A), I=Res(G_m,A), and G_m=1+X+...+X^(m-1).
Both integers are positive (the roots are nonreal conjugate pairs, and
F_n does not vanish on the unit roots; see #66 or check each determinant
is positive in the finite calculation). The discriminant has square
class (-1)^((n-1)/2) n P I since L^(n-1) is a square.

For positive integers u,b write strip(u,b)=u with *every* prime divisor
of b removed to its full multiplicity. It is computed without factoring:
repeat u←u/gcd(u,b) until the gcd is 1, keeping b unchanged.
Put U=strip(P,L), V=strip(I,L). Then:

* gcd(U,V)=1 is a certificate that there is **no** prime p>n dividing
  both P and I, not merely that none was found below a search cutoff.
  Conversely gcd(U,V)>1 certifies actual shared support, but not parity
  cancellation by itself.
* If strip(U,V) is nonsquare, some p>n has v_p(P) odd and v_p(I)=0.
  Thus this p has odd discriminant valuation. The certificate needs
  only integer square root, not a factorization or an explicit p.
  The analogous test strip(V,U) works with the two factors reversed.
* Even when the private parts are square, this does not imply the
  discriminant is square: overlaps can have odd total parity, and
  primes ≤n were intentionally removed.

## Compressed determinants

Use A mod (X^n-1) with coefficients a_j, 0≤j<n. Put
c_k=Σ_j a_j a_(j+k mod n). The symmetry c_k=c_(n-k) is kernel-checked in `Yamamura.Research.CyclicAutocorrelation` as reindexing over `ZMod n`. For every n-th root z
\[
A(z)A(z^{-1})=B(z+z^{-1}),\qquad
B(T)=c_0+\sum_{k=1}^{(n-1)/2} c_k S_k(T).
\]
Here S_0=2, S_1=T, S_(k+1)=T S_k−S_(k-1). The centered reciprocal
identities are
\[
z^{-(n-m)/2}\Phi_n(z)=1+\sum_{i=1}^{(q-1)/2}S_{im}(z+z^{-1}),
\qquad
z^{-(m-1)/2}G_m(z)=1+\sum_{i=1}^{(m-1)/2}S_i(z+z^{-1}).
\]
The two right-hand polynomials in T are monic and have simple roots,
one per inverse pair (equal sums imply identical quadratics
X²−TX+1). The determinants of multiplication by B in the two trace
quotients therefore equal P and I, with half the dimensions of the
uncompressed quotients. Use fraction-free Bareiss arithmetic only.

## Replay and limits

Run: node Yamamura/Research/prime_power_cancellation_audit.js

In hosted V8, every odd prime power n=q^a≤169 with a≥2 was checked
using the exact determinants. For all eight, gcd(U,V)=1 and **both**
private integers were nonsquare. In particular, for the six square
degrees there are at least two distinct odd-valuation primes p>n,
one from each norm. This is an existence certificate even where the
small optional trial division found no explicit prime.

| n | bit length of U | bit length of V | shared primes p>n | primitive odd-valuation primes found by optional bounded trial |
|---:|---:|---:|:---:|:---|
| 9 | 68 | 22 | none | 1531 |
| 25 | 693 | 134 | none | none found |
| 27 | 652 | 289 | none | 109, 163 |
| 49 | 2998 | 427 | none | none found |
| 81 | 6277 | 3020 | none | 163, 25111 |
| 121 | 19009 | 1727 | none | none found |
| 125 | 17514 | 4193 | none | none found |
| 169 | 38151 | 2933 | none | none found |

The optional named-prime scan stops at 200000 or four witnesses; it
does not enter the support certificate. At n≤81 the two determinants
were each checked against an uncompressed computation (10 comparisons).
Additionally the cyclic norms in dimensions n, m, and 1 independently
matched both stripped coefficients for n=9,25,27,49. The n=169 row
took about 80 s in hosted V8, peak memory not available. Standalone
Node was not run.

Lean 4, cache, standard tests, and repository verifier **not run**.
First formal goal: the autocorrelation formula in the cyclic
quotient, then the two trace identities and determinant norm lemma.
Next: lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py.

This does not claim all prime powers have a private odd valuation.
The next pointwise problem is to replace these exact finite checks
with a uniform bound on or exclusion of gcd(U,V), and a proof that
some private part cannot be square. The proof graph and fixed target
are unchanged.
