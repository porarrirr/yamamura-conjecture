# Two-sided safe edges: primitive angular signs and an exact lift digit

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#481](https://github.com/porarrirr/yamamura-conjecture/pull/481),
[#600](https://github.com/porarrirr/yamamura-conjecture/pull/600),
[#605](https://github.com/porarrirr/yamamura-conjecture/pull/605).
This concerns \(p=2q\pm1\), \(n=q^2\) (a probe about twice the
square root), not the below-root shape \((2p^m\pm1)^2\) of #603.
It gives a pointwise test if this probe is prime, not a proof that
a pointwise witness always exists.

Set \(q=2b+1\) odd, \(p_+=4b+3\), \(p_-=4b+1\), and assume the
chosen p is prime and q>1. The leading depth is 1 and the
harmonic digit is b:
\[
q^2=bp_++b+1=bp_-+3b+1 .
\]
Write \(H_j(X)=\sum_{i=1}^j X^i/i\), \(K_b=bH_b/X\),
\(S_j(X)=1+\cdots+X^{j-1}\). The original \(F_n=1+H_n\), with
\(F_n'=S_n\). At p its normalized polynomial reduces to
\(pF_n(X)\equiv X^p K_b(X^p)/b\).
The Frobenius map permutes any of the conductor packets; their
degrees are even and their products of roots equal 1. Thus the
angular representatives in nonsingular packets are the products
of \(S_q(\alpha)\), \(S_{q^2}(\alpha)\), or
\(S_q(\alpha^q)\) over the harmonic roots \(\alpha\), with a
nonzero square prefactor \(b^{-\deg(\text{packet})}\).
The last of these is the factor \(S_{q^2}/S_q\), and is precisely
the primitive order-\(q^2\) factor for prime q.

## An exact neutral top-packet mechanism

In any odd-characteristic quadratic extension with involution
\(\sigma\), if \(u^\sigma=u^{-1}\), then for odd \(q=2b+1\)
\[
 S_q(u)=u^b\left(1+\sum_{j=1}^b(u^j+u^{-j})\right).
\]
The parenthesis lies in the base field; \(u^b\) has norm 1.
Consequently the relative norm is an **exact square**, including
zero, not just a square class after a nonsingularity hypothesis.
This applies to \(u=\alpha^q\) for a Frobenius orbit of even degree
whenever the relative norm to its half-degree subfield has order
dividing q. It is not necessary for \(\alpha\) itself to have
relative norm 1.

## Linear and quadratic angular factors at the two edges

Let \(G=X^2-TX+N\) be irreducible over \(\mathbb F_p\), with roots
\(\alpha,\beta=\alpha^p\). Define \(D=G(1)=1-T+N\neq0\),
\(\delta=\alpha^q\), \(z=\alpha^{(p^2-1)/4}\),
and \(\chi=\chi_p(N)=z^2\). Denote the three rational norm
representatives for this quadratic harmonic orbit by
\(A=\mathrm N(S_q(\alpha)),J=\mathrm N(S_{q^2}(\alpha)),
B=\mathrm N(S_q(\alpha^q))\). Thus \(J=AB\).

* **Plus edge.** Here \(q^2=(p^2-1)/4-q\), so
  \(\alpha^{q^2}=z/\delta\), and
  \(\delta^p=\chi\,\delta^{-1}\).
  If \(\chi=1\), the top packet \(B\) is an exact square by the
  norm-one argument. The signs of \(A,J\) both equal
  \(z\,\chi_p(D)\). To see this, for a norm-one element \(v\ne1\)
  take a square root \(t\) in the quadratic field: such a lift
  exists because the norm-one group lies in the square subgroup
  of the full multiplicative group. The scalar
  \(t^{p+1}=v^{(p+1)/2}\) is a sign.
  The identity \(\mathrm N(v-1)=-(t-t^{-1})^2\) shows
  \(\chi_p(\mathrm N(v-1))=v^{(p+1)/2}\) here:
  if \(t^{p+1}=1\) the difference is anti-invariant, with
  nonsquare square in the base; if it is −1 the difference is
  invariant. Also \(\chi_p(-1)=-1\).
  Take \(v=\delta\) and \(v=\delta^q\), noting q is odd.
  Here \(\delta\ne1\) since q divides \(p-1\) and the orbit is
  genuinely quadratic.
  If \(\chi=-1\), then \(z^p=-z\). The exact identities are
  \[
   AD=\delta^{-1}-\delta,\quad
   JD=-z(\delta+\delta^{-1})=-N^{(p-3)/4}T,\quad
   B=-z\,T/(\alpha-\beta).
  \]
  The first follows by multiplying \((\delta-1)(-\delta^{-1}-1)\);
  the second by multiplying \((z/\delta-1)(z\delta-1)\).
  To simplify, use \(\delta^2=\beta/\alpha\) and
  \(z/\alpha^{(p+1)/2}=N^{(p-3)/4}\).
  The trace \(T\) cannot be zero here: it would imply
  \(\alpha^{p-1}=-1\) and \(\chi=1\) since \(4\mid p+1\).
* **Minus edge.** Here \(q^2=(p^2-1)/4+q\),
  \(\alpha^{q^2}=z\delta\), \(z\in\mathbb F_p\),
  \(\delta^p=\chi\,\delta\), and \(\delta^2=N\).
  If \(\chi=1\) then \(\delta\in\mathbb F_p\) and \(B\)
  is the square of a base-field value. If \(\delta=1\),
  \(A=J=0\) but \(B=q^2\ne0\); otherwise the signs of
  \(A,J\) are both \(\chi_p(D)\), since the two numerators
  are squares. The only possible zero has \(\delta=1\):
  \(z\delta=1\) would otherwise give \(\delta=-1\), but then
  \(z=\delta^{(p-1)/2}=1\), a contradiction.
  If \(\chi=-1\), the exact identities are
  \[
       AD=1-N,\qquad JD=1+N,\qquad B=(1+N)/(1-N).
  \]
  They are nonzero as \(N\) is nonsquare while \(1,-1\) are square.
  In particular the primitive sign in this case is
  \(\chi_p(1-N^2)\).

For a rational nonzero harmonic root a, at the plus edge
\(a^q=\chi_p(a)\), so the top factor is q when a is square,
and 1 otherwise. For a≠1 square both lower and total residues
vanish; for a nonsquare they equal \(-2/(a-1)\).
At the minus edge \(a^q=\chi_p(a)a\) and \(a^{q^2}=a\), hence
the total representative is 1 for \(a\ne1\) and q² for \(a=1\).
In particular a negative rational lower packet sign at the
minus edge is canceled by the corresponding top packet sign.
These formulas account for linear and quadratic factors with
their multiplicities; they do not silently identify the signs
of higher-degree factors. In fact at q=113, p=227 the actual
irreducible cubic X³+15X²−46X−73 in K_56 has root norm
73, a square mod 227, but top-packet norm 199 is nonsquare. Thus the
quadratic square-norm criterion does not extend to cubic factors. For prime q, the order-\(q^2\) sector
cannot be singular on either edge: the order of p modulo q²
is q or 2q, exceeding \(b-1\). All remaining singular roots
are therefore in the lower packet, linear on the plus edge
and quadratic on the minus edge, and on the minus edge their
valuation contributions are always even.

## Two-sided first digit and arbitrary precision

Let r be a singular q-torsion element in the appropriate residue
extension, and \(\xi\) its Teichmüller lift. The reduction
condition is \(H_b(r^p)=0\). Define \(L(r)=H_{p-1}(r)\), with
denominators taken in characteristic p. Writing \(q^2=bp+r_0\),
decompose the original sum by its p-multiples and by the
b complete p-unit blocks followed by a remainder:
\[
 pF_{q^2}(\xi)\equiv H_b(\xi^p)
       +p\{1+S_b(r^p)L(r)+(r^p)^b H_{r_0}(r)\}\pmod {p^2}.
\]
At the plus edge \(r^p=r\), \(r_0=b+1\), and
\(r^b H_{b+1}(r)=r^{2b+1}/(b+1)=4\) by singularity
and \(r^q=1\). At the minus edge \(r^p=r^{-1}\),
\(r_0=3b+1\), and reflection i→p−i gives
\(H_{r_0}(r)=L(r)+r^{-1}H_{b-1}(r^{-1})\).
The latter harmonic part contributes \(-r^{-(2b+1)}/b=4\).
Hence the **exact first normalized digit** on the two edges is
\[
 \frac{pF_{q^2}(\xi)}p\bmod p
 =
 \begin{cases}
  5+H_b(\xi)/p+S_b(r)L(r) & p=2q+1,\\
  5+H_b(\xi^{-1})/p+S_{b+1}(r^{-1})L(r) & p=2q-1.
 \end{cases}
\]
The same constant 5 has two different algebraic sources.
The statement needs only odd q and \(r^q=1\) and applies in an
unramified quadratic extension when the minus root is nonsplit.
The six plus-edge digits from #605 are rederived independently.

A first digit of zero need not end the computation. For any precision
\(k\ge2\), with \(Y=\xi^p\) and
\(L_{a,j}(\xi)=\sum_{i=1}^a \xi^i/i^j\), the exact general
depth-1 block formula is
\[
\begin{split}
 pF_n(\xi)\equiv p+H_b(Y)+p\sum_{h=0}^{k-2}(-p)^h
 \left(
    L_{p-1,h+1}(\xi)\sum_{j=0}^{b-1}j^hY^j
       +Y^b b^h L_{r_0,h+1}(\xi)
 \right)\pmod{p^k}.
\end{split}
\]
Expand \(1/(i+jp)\) geometrically; use \(0^0=1\) at h=0.
The discarded next term in each lower block is divisible
by \(p^k\) after multiplication by p. This uses
\(O(k(p+b))\) additions/multiplications using sequential powers
and inverse powers (unit inversions can also be batched),
not a loop up to \(n\) at each lift. It works on arbitrary
monic unramified extensions, and is not claimed to improve
#600's polylogarithmic reciprocal projection at precision two.
The Python checker compares this formula to the original dense
sum through precision five in nonsplit degree-two rings.

## A ramified tower consequence, and a genuine edge failure

For each of the six strict-Q3 prime seeds q=29,41,83,113,233,239
of #605, with the prime \(p=2q+1\), the original normalized
valuation is \(2-q^2\), odd. The isolated digits are
9,15,55,105,26,259. In the **constant-free** seed \(pH_{q^2}\)
needed by [#481](https://github.com/porarrirr/yamamura-conjecture/pull/481),
subtract p, so the singular digits are instead
8,14,54,104,25,258, still nonzero. The identity's leading
harmonic sums are respectively 35,22,26,78,101,202, all nonzero
at the respective primes. Thus the shallow cofactor transfer
of #481 applies: for every a≥1 the full discriminant of
\(q^2 p^{2a}\) is nonsquare over \(\mathbb Q_p\), because the
actual constant-free cofactor resultant has one odd valuation.
Each such tower returns to strict Q3 infinitely often, since
\(2\log_2 p\) is irrational (so its phases are dense).
For example \(q=239,p=479,a=1\) gives strict-Q3 degree
13,105,899,361. This is an extension to ramified towers, not
a first-coverage claim for the six base degrees themselves.

Conversely \(q=653,p=1307\) gives an actual strict-Q3 safe
pair for which the full discriminant is locally **square**:
there is no singular root, and the normalized unit of
\(p^{n-1}\mathrm{disc}(F_n)/n\) is 973 = 377² mod 1307.
The other edge 1305 is composite. The degree is not a
counterexample: at p=7, depth 6 and Band 3, its full unit
representative is 3, nonsquare. At 1307 the constant-free
seed has the same nonzero positive unit, and the identity
residue is 262, so #481 also makes 1307 a local-square
prime at all degrees \(653^2\cdot1307^{2a}\).
This is not a claim that those towers have square rational
discriminant.

## Verification boundaries

Lean checks the band identities, both constants, the exact
reciprocal denominator expansions, the quadratic norm arithmetic,
the reciprocal packet squared identity and the anchor modular
arithmetic. The Frobenius/discriminant connection and tower transfer
are mathematical proofs with the cited dependency, not a Lean
proof of the fixed endpoint.

    python3 Yamamura/Research/check_safe_edge_two_digit.py
    python3 scripts/verify.py

Still open: a negative full sign or odd valuation at a probe for
every prescribed high-quarter odd square.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.SafeEdgeTwoDigit` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,202 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.SafeEdgeTwoDigit` compiles under Lean 4.36 and is kernel-checked: both safe-edge index/constant identities, reciprocal expansions, norm algebra, the reciprocal-packet square, and exact anchor arithmetic behind the two-sided safe-edge resolution. Registered as graph node `safe-edge-two-digit-input`. The local-field linkage, quadratic neutrality classification, and tower transfer remain unformalized.
