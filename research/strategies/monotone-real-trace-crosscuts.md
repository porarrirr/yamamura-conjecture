# Monotone squared critical values and real divided-difference cuts

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7581560777)), #24, #262, #275, #367, #495 and #543. The real trace representation and complex critical-value distinctness are prior. The new input is strict positivity of **all positive-order divided differences of squared real trace values**, an enclosure for the shift roots, and the resulting nonzero real intersection certificates. This does not replace the actual split-support problem by a model of independent residues.

## Exact positive kernel and enclosure of the shift roots

Write \(h_n(z)=\sum_{j=1}^n z^j/j\). At every nonidentity \(n\)-th root \(z\) it has the integral representation
\[
h_n(z)=\int_0^1 w(t)\frac{z}{1-tz}\,dt,\qquad w(t)=1-t^n .
\]
Indeed the geometric sum in the original integral has numerator \(1-(tz)^n=1-t^n\). We may use the right-hand side as an extension away from those roots; we do **not** identify it with the polynomial away from \(z^n=1\).

Put \(x=\Re z\in[-1,1)\), \(D(t,x)=1-2tx+t^2\), and \(K(t,x)=(x-t)/D(t,x)\). The latter is the real part of \(z/(1-tz)\). For \(x<y<1\),
\[
\frac{K(t,y)-K(t,x)}{y-x}
=\frac{1-t^2}{D(t,x)D(t,y)}>0\qquad(0<t<1).
\]
More generally the \(k\)-th divided difference at distinct \(x_0,\ldots,x_k\), ordered on the real line, is
\[
 K(t;[x_0,\dots,x_k])=
 (2t)^{k-1}\frac{1-t^2}{\prod_{j=0}^k D(t,x_j)}\quad (k\ge1).
\]
The first case is the displayed gap, and the induction is the difference of reciprocals with the common middle factors retained. The kernels are continuous on the relevant compact sets, since no node is 1.

Let \(S(x)=2\Re h_n(z)\) and \(W(x)=|h_n(z)|^2\), understood on the nodes by the integral extension just described. For the double integral defining \(W\), use
\[
\frac{1}{(1-tz)(1-u\bar z)}
=\frac{1/(1-tz)+1/(1-u\bar z)-1}{1-tu}.
\]
Its real part is \((1+tK(t,x)+uK(u,x))/(1-tu)\). Set \(a(t)=\int_0^1 w(u)/(1-tu)\,du\), extending the endpoint under the integral with its removable value. The bound \(w(u)/(1-tu)\le1+u+\dots+u^{n-1}\) justifies the rearrangements and gives \(0<a(t)\le H_n=\sum_{j\le n}1/j\). By symmetry and cancellation of the constant kernel, for each positive-order divided difference indexed by \(I\),
\[
 S[I]=2\int_0^1 w(t)K(t;I)\,dt,\qquad
 W[I]=2\int_0^1 w(t)K(t;I)\, t a(t)\,dt .
\]
Consequently \(S[I]>0\) and \(0<W[I]/S[I]<H_n\); the ratio is a weighted mean of \(t a(t)\), strictly between the endpoints in the interior. For the actual trace coordinate \(Y=z+z^{-1}=2x\), these divided differences each acquire the same factor \(2^{-k}\), so the ratio is unchanged.

For the rational constant shift \(c\), the squared harmonic value is \(c^2+cS+W\). Thus it is strictly increasing in the real trace at all the nodes for every \(c\ge0\); for all \(c\le-H_n\) it is strictly decreasing. Every pair or higher divided-difference comparison vanishes at exactly one real negative shift \(c=-W[I]/S[I]\in(-H_n,0)\). This is stronger than distinctness of the complex critical values, which does not imply distinctness of their moduli.

As an optional ordering refinement, replacing one or more sorted nodes by larger nodes strictly raises \(W[I]/S[I]\) (at fixed \(k\) with at least one node changed). The ratio of new to old positive weights is a product of \(D(t,x)/D(t,y)\) for \(x\le y\), increasing in \(t\) because \(t/D(t,y)\) has derivative \((1-t^2)/D(t,y)^2>0\). The function \(t a(t)\) also increases strictly. The covariance identity for two monotone functions under the old normalized weight proves the assertion strictly. This orders roots only for comparable node tuples, not for every pair of arbitrary tuples.

## Integral cross cuts and higher collision counts

Let \(L=\operatorname{lcm}(1,\ldots,n)\), let the **integer** constant shift be \(T\), and use \(A_T(X)=T+L h_n(X)\). On \(n\)-th roots, \(A_T(z)A_T(z^{-1})\) is the evaluation of a real trace polynomial \(B_T(Y)\in\mathbb Z[T,Y]\): multiply in the cyclic quotient and replace every \(z^j+z^{-j}\) by its monic trace recurrence. Its actual shift is \(T=L\).

For disjoint conductor blocks \(D,E\), with trace root sets \(X_D,X_E\), put
\[
 J_{D,E}(T)=\prod_{u\in X_D,\ v\in X_E}
             \frac{B_T(v)-B_T(u)}{v-u}.
\]
The division is a divided difference of an integral polynomial, not a division in the integer certificate. Galois invariance and algebraic integrality make \(J_{D,E}\in\mathbb Z[T]\). Every factor is linear in \(T\) with positive slope and intercept and has root in \((-LH_n,0)\). Consequently it has strictly positive integer coefficients and is nonzero at \(T=L\), without trying scalar twists or selecting an auxiliary evaluation. Equivalently it is the cross resultant of the trace-value characteristic polynomials divided by the cross resultant of the original trace polynomials, with the consistent orientation.

For \(p\nmid n\), distinct geometric reciprocal pairs remain distinct in trace after reduction: the trace determines \(X^2-YX+1\). If two actual conductor norms have positive valuation, there are zeros of the corresponding \(B_L\) on both trace blocks. Their quotient then vanishes modulo a prime in the splitting field; hence \(p\mid J_{D,E}(L)\). This gives the usual complementary-block witness logic: if a prime has odd valuation in one block and avoids this cross cut, the other block cannot cancel it. The filter is not comparable by inclusion to the ordinary complex cross index, as the controls show.

More generally take a Galois-stable family of subsets \(I\) of size \(k+1\) of trace nodes. The product of the \(k\)-th divided differences of \(B_T\) over that family is a nonzero integer polynomial with the same negative shift-root enclosure. Integrality follows because the divided difference of \(Y^j\) is the complete homogeneous polynomial of degree \(j-k\) in the nodes (zero for \(j<k\)). If \(p>n\) and \(r\) distinct trace nodes each satisfy \(v_p(B_L)\ge a\), all \(\binom{r}{k+1}\) of their subsets contribute at least \(a\) to the valuation of the certificate for the family of all subsets: each divided difference is a sum of their values divided by unit node differences. Other factors are integral. This includes uneven block intersections by retaining just the subsets required for the cut. No bound claiming that some prime avoids every cut is made.

## A cubic trace quotient, including at ramified primes

One can strengthen the pair certificate by using the **unreduced** symmetric Laurent polynomial \(A_T(z)A_T(z^{-1})=B^*_T(z+z^{-1})\). It still has coefficients in \(\mathbb Z[T]\) in the trace recurrence and agrees at the nodes with \(B_T\). Unlike its cyclically shortened representative, it retains the derivative information. Differentiation with respect to \(z\) gives a difference of two terms containing \(A_T'(z)=L G_n(z)\) and \(A_T'(z^{-1})=L G_n(z^{-1})\). Both vanish at the nodes, and \(1-z^{-2}\ne0\), so \( (B_T^*)'(u)=0\) at each nonidentity trace \(u\), coefficientwise in \(T\).

For an integral polynomial \(P\) stationary at \(u,v\), Taylor factorization at \(u\) gives \(P(X)-P(u)=(X-u)^2 V(X)\). At \(v\), writing \(\delta=v-u\), the derivative gives \(2V(v)=-\delta V'(v)\). Hence \(\delta^3\mid 2(P(v)-P(u))\). At odd primes this proves local cubic integrality. At primes above 2 the trace gap is a unit for distinct reciprocal pairs of odd order, so integrality holds there as well. Apply this coefficientwise to \(B_T^*\). Thus the product of the **cubic** trace quotients \((B^*_T(v)-B^*_T(u))/(v-u)^3\) is also in \(\mathbb Z[T]\), still with positive coefficients and the same shift-root enclosure. It subtracts precisely twice the real cyclotomic cross-resultant valuation from the first-quotient cut. Above the degree this does not change prime support.

At any prime, if \(a=v_p(B^*_T(u)), b=v_p(B^*_T(v))\) and \(\delta=v_p(v-u)\) using \(v_p(p)=1\) in the splitting field, that factor contributes at least \(\max(0,\min(a,b)-3\delta)\). The analogous first-quotient bound uses \(\delta\) rather than \(3\delta\). Both agree when reductions of the traces differ. The needed local gap is the sum of the two ordinary cyclotomic distances, by \(z+z^{-1}-w-w^{-1}=(z-w)(1-(zw)^{-1})\). This is a real-trace counterpart to the complex cubic quotient in #275, not an assumption that ramified collisions always have unit gaps.

## Checked arithmetic

- At \(n=25,d=5,e=25\), exact interpolation of the real shift index gives degree 20 with positive integer coefficients. An independent exact Sturm test places all 20 roots in \((-102157567401,0)=(-LH_{25},0)\). At the actual shift the real index has 1,380 bits, or 1,371 after cubic normalization, versus 2,744 bits for the ordinary complex first-quotient index. At \(p=101\) the ordinary complex index vanishes and the real one does not; at \(p=599\) the reverse holds. These are concrete non-domination controls, not actual discriminant collisions.
- At \(n=63,d=3,e=9\), the real first and cubic index valuations at 3 are respectively 14 and 12, matching the two subtracted powers of the real cyclotomic cross resultant.
- For \(n=9\), the replay computes the product over all triples of the second divided differences of the *actual* squared trace polynomial directly in \(\mathbb Z[\zeta_9]\); the result is a positive rational integer.
- At strict-Q3 \(n=111^2=12321\), the exact conductor-9 norm has valuation one at both \(19387\) and \(19423\); after dividing by the respective prime the residues are \(10550\) and \(15960\). Both primes exceed the degree. Every complementary real trace cut is a unit at both primes (seven conductors). Independent direct real resultants and complex polynomial gcds of the original folds also exclude any complementary zero. Thus both primes have **odd valuation in the full actual discriminant**, using the standard discriminant/conductor-product identity. There is no claim of first nonsquareness for this degree.

Lean verifies the root-of-unity kernel and its single integral, the complex-to-real identities, reciprocal divided-difference step, stationary cubic divisibility up to 2, the strict integral-ratio transfer under the stated continuity and positivity inputs, trace separation over a field up to inversion, and strict-Q3 arithmetic for the witness degree. The double-integral marginalization, integrality at 2, higher trace/cut assembly, and the exact witness computations are separate prose/FLINT evidence.

Replay:

    python3 Yamamura/Research/check_monotone_real_trace.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Verification: Lean 4.36.0 via Elan, 6,020 build jobs, two kernel module replays, and eight harness tests passed; ten direct and 4,575 transitive imports. Exact checker: 5.337 seconds wall, 116,648 KiB peak child RSS, Python 3.12.16, python-flint 0.9.0 and SymPy 1.14.0.

The missing uniform obligation is still to obtain an odd-valuation prime that escapes the complementary cuts for every Q3 odd square, not simply to calculate the cuts at more individual degrees.

## Lean verification status

`Yamamura.Research.MonotoneRealTrace` compiles under Lean 4.36 and is kernel-checked: positivity of the resolvent denominator, strict monotone separation of the real trace kernel, the complex resolvent realness on the unit circle, the double-resolvent algebra, and strict-Q3 arithmetic. Registered as graph node `monotone-real-trace-input`. The double-integral assembly, integrality in the trace field, and the degree-adaptive escape remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.MonotoneRealTrace` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (6,020 build jobs; kernel replays of `Yamamura.Research.MonotoneRealTrace` and `Yamamura.Target`; import/axiom audit clean).
