# Nonzero actual units near every sufficiently large prime square

[Parent #1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
Extends the reciprocal-tail graph method of
[#596](https://github.com/porarrirr/yamamura-conjecture/pull/596).
This is a below-degree **nonvanishing** theorem near the square root,
not the above-degree rank or odd-support results of #593–595. No
change to the final target or proof graph.

## Pointwise assertions

1. Let \(q\) run over odd primes, \(n=q^2\), and
   \(I_q=(q,q+q^{21/40}]\). For **each sufficiently large \(q\)**,
   at all but \(O(\sqrt q)\) primes in \(I_q\), the normalized unit
   of the actual discriminant is nonzero mod \(p\). The interval has
   \(\gg q^{21/40}/\log q\) primes, so the proportion surviving tends
   to one, with no restriction on the odd part of \(q-1\) or on the
   phase defining Q3. This does not give the sign of any survivor.
2. More generally let \(s=aq\) be odd with \(q\) prime and
   \(q\ge s^{181/200+\varepsilon}\), for some fixed
   \(\varepsilon>0\). In \(I_s=(s,s+s^{21/40}]\), on a
   \(1-o(1)\) proportion of primes (pointwise in \(s\)), no
   nontrivial common root of \(S_{s^2}\) and the harmonic band has
   order divisible by \(q\). Consequently the only obstructions
   to a nonzero full unit there are in the conductors dividing
   \(a^2\). Their actual signs and cancellations are not controlled
   by the assertion. When \(a\) is fixed the same
   \(O_a(\sqrt s)\) exceptional bound suffices for the \(q\)-sector.

The short-interval lower bound used here is stronger than bare
existence: the final inequality (p. 561) of
[Baker–Harman–Pintz](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf)
gives \(\pi(s+s^{21/40})-\pi(s) > 0.09\,s^{21/40}/\log s\)
for sufficiently large \(s\). No lower bound in residue classes or
independence assumption about primes in the interval is used.

## Actual resultant and conductor split

Fix \(p=s+h\in I_s\), \(b=\lfloor s^2/p\rfloor\),
\(t=p-1-b\), \(H=\lfloor s^{21/40}\rfloor\). Then \(t<2h\le 2H\),
\(b-1<s\), and for large \(s\), \(2\le b<p\);
\(pF_{s^2}\bmod p\) is \(H_b(X^p)\), where
\(H_b(X)=\sum_{j=1}^bX^j/j\). Since \(p\nmid s\), the root product
over \(S_{s^2}\) gives
\[
 \operatorname{Res}(S_{s^2},pF_{s^2})\equiv
 b^{1-s^2}\prod_{\alpha:K_b(\alpha)=0}S_{s^2}(\alpha)\pmod p,
 \qquad K_b=bH_b/X .
\]
This follows because Frobenius permutes the roots of \(S_{s^2}\)
and their product is one. A zero on the right is equivalent to a
common nontrivial torsion root. The disallowed \(1\) does not satisfy
\(S_{s^2}(1)=0\), since \(p\nmid s\).

The reciprocal polynomial
\(Q_t(X)=X^{-t-1}(L_p(X)-H_t(X))\) of #596 has the same root orders
as \(K_b\), with roots replaced by their inverses. Thus the unit
vanishes precisely when there is a root \(x\ne1\) of \(Q_t\) of
order dividing \(s^2=a^2q^2\), and \(\deg Q_t=b-1\).
A surviving nonzero unit gives \(v_p(\operatorname{disc}F_n)=-(n-1)\),
an **even negative** valuation, because the rational scaling is
\(n/p^{n-1}\). This is not a claim that the unscaled rational
discriminant is a \(p\)-adic unit.

Assume \(q>a\), so \(q\nmid a\), and \(H<q\), as is the case in
the assertion for large \(s\). Put \(f=\operatorname{ord}_q(h)
=\operatorname{ord}_q(p)\). Any irreducible root orbit carrying a
\(q\)-divisible order has length at least \(f\): from
\(x^{p^\ell}=x\) one gets \(q\mid p^\ell-1\).

* If its order is divisible by \(q^2\), its residue degree is a
  multiple of \(\operatorname{ord}_{q^2}(p)\). This is \(qf\)
  unless \(p^{q-1}=1\bmod q^2\), in which case it is \(f\).
  Reduction from units mod \(q^2\) to units mod \(q\) has kernel
  of order \(q\), so these are the only two possibilities.
  The lifted degree \(qf>s\) when \(f>a\), excluding the root.
* Otherwise, when its order is divisible by \(q\), it divides
  \(a^2q\), so \((x^p)^a=(x^h)^a\) because \(p-h=aq\).
  Such roots lie **simultaneously** on the graph
  \(Z^a=X^{ha}\) with \(Z=x^p\). The whole Frobenius orbit
  stays on that graph. Bound its size as below, then choose
  \(f\) exceeding the bound to exclude an entire orbit.

## Simultaneous graph estimate

Let \(p\) be odd prime, \(1\le a,h\), and let \(H_0(X)\in\mathbb F_p[X]\)
have degree at most \(t<p-1\). Then
\[
 \#\{x\ne0,1:L_p(x)=H_0(x),\ (x^p)^a=x^{ha}\}
 \ \ll\ p^{2/3}(h+1)^{1/3}a^{2/3}
         + a\sqrt{p(t+h+1)}, \tag{1}
\]
counting distinct roots in the algebraic closure.
For \(a>1\), the main term saves a factor \(a^{1/3}\) over
summing the #596 graph bound separately on the \(a\) possible
Frobenius multipliers. We need this saving when \(a\) grows.

Choose \(\Phi(X,Y,Z)\) with respective degrees less than \(A,B,C\),
and set \(\Psi(X)=\Phi(X,L_p(X),X^p)\).
If \(AB<p\), this is nonzero for nonzero \(\Phi\): remove its lowest
power of \(Z\), reduce mod \(X^p\), and use the rectangular lemma in
#596. For convenience, that lemma follows by substituting
\(X=1-\exp(-U)\) mod \(U^p\), after which the \(AB\) coefficients
are measured by the confluent jet map at \(0,-1,\dots,-(A-1)\);
it is injective by counting root multiplicities, since \(AB<p\).

Use \({\cal D}=X(X-1)\partial_X+(Z-X)\partial_Y\), since
\(X(X-1)L_p'=X^p-X\). For each \(0\le i<M\), substitute
\(Y=H_0(X)\) in \({\cal D}^i\Phi\), and reduce all powers of \(Z\)
by \(Z^a=X^{ha}\), which uniquely gives a remainder of \(Z\)-degree
less than \(a\). Before substitution the total \((X,Z)\)-degree
is at most \(A+C+i-2\), \(Z\)-degree at most \(C+i-1\),
and \(Y\)-degree below \(B\); after reduction \(X\)-degree is at most
\[
 A+C+i-2+t(B-1)+h(C+i-1).
\]
All the remainders vanish identically by imposing at most
\(aM(A+tB+(h+1)(C+M))\) linear conditions. This imposes vanishing
at **all** multipliers, without using any splitting hypothesis for
the polynomial \(Z^a-X^{ha}\).

Set \(B=C=\lfloor m/4\rfloor\), \(A=\lfloor p/(2B)\rfloor\),
\(M=\lfloor B^2/(4a)\rfloor\), with
\[
 m=\min\big((p a/(h+1))^{1/3},\,\sqrt{p/(t+h+1)}\big).
\]
If \(B<3\) or \(B^2<8a\), the original polynomial \(L_p-H_0\)
has at most \(p-1\) roots, already \(O(p a/m)\). Otherwise
\(M\ge B^2/(8a)\), \(0<M<p\) and \(AB<p\).
Since \(tB+(h+1)(B+M)\le A\), there are at most
\(2aAM<AB^2\) constraints. Every graph point in the claim is a
zero of \(\Psi\) of multiplicity at least \(M\): under specialization
\({\cal D}\) is \(X(X-1)d/dX\), with unit coefficient at the points,
and \(M<p\). Thus the count is at most
\((A+2pB)/M=O(p a/m)\), which is (1).

For \(p\in I_s\), \(t<2H\), set
\[
 D=C_0\big(s^{101/120}a^{2/3}+a\,s^{61/80}\big)
\]
for a sufficiently large **absolute** constant \(C_0\). It bounds (1)
uniformly over the interval and may be taken to dominate \(a\).
We exclude all \(q\)-divisible orders once \(f>D\) and \(p\) is
not an exceptional lift.

## Counting the bad primes without short character sums

For lifted-order exceptions, \(p^{q-1}=1\bmod q^2\),
the residue subgroup has cardinality \(q-1\). For example each
nonzero residue mod \(q\) has exactly one lift satisfying the equation,
by linear expansion modulo \(q^2\). If \(N\) primes in \(I_s\) are in
that group, their unordered pair products, repetitions allowed,
are \(N(N+1)/2\) distinct positive integers (unique factorization)
in an interval of width at most \(2sH+H^2\). These products remain
in the subgroup mod \(q^2\). In our range \(2sH+H^2<q^2\) for
large \(s\), so all residues of the pair products are distinct.
Thus \(N(N+1)/2\le q-1\).

For each \(d\mid q-1\) with \(d\le D\), let
\(A_d=\{1\le h\le H:h^d=1\bmod q\}\).
The \(d\) subgroup residues contain the products of pairs from
\(A_d\); each residue has at most \(1+\lfloor H^2/q\rfloor\)
representatives in \([1,H^2]\), and each integer product \(u\)
has at most \(\tau(u)\) ordered factorizations. Consequently
\[
 |A_d|^2\le d(1+\lfloor H^2/q\rfloor)\max_{u\le H^2}\tau(u).
\]
Taking the union over \(d\mid q-1\), \(d\le D\), and using
\(\tau(m)=m^{o(1)}\), the number of small-order integer gaps
is at most \(H s^{o(1)}\sqrt{D/q}\)
(\(H^2/q\gg s^{1/20}\)); this already bounds the prime gaps.
For \(a=1\), \(D/q=O(s^{-19/120})\), so small orders contribute
\(O(s^{107/240+o(1)})=o(\sqrt s)\). For \(a\) fixed the same
exponents work. In the dominant-prime case put
\(\kappa=\log q/\log s\) with \(\kappa\ge181/200+\varepsilon\).
Then
\[
 D/q\ll s^{181/120-(5/3)\kappa}+s^{141/80-2\kappa}
       =O(s^{-5\varepsilon/3}).
\]
The small-order exceptional count is
\(H s^{-5\varepsilon/6+o(1)}\) and the lift exceptions
are \(O(\sqrt q)\). Both are \(o(s^{21/40}/\log s)\)
for fixed \(\varepsilon>0\), giving the claims pointwise.

## What the cut does not decide

A near-root unit certified to be nonzero can have either sign.
For example \(s=41,p=47\) gives residue 9 (square);
\(s=59,p=67\) gives 66 (nonsquare). Both have primitive gap
and nonexceptional lift, so excluding zeros even under stronger
order constraints does not decide the remaining product. An
exceptional lift in the arithmetic count need not create a zero:
\(s=5,p=7\) is exceptional modulo \(25\), but the actual
unit 3 mod 7 is nonzero and nonsquare.

For \(a>1\) the result does not discard the low conductors of orders
dividing \(a^2\). At strict-Q3 \(165^2=27225\) and \(p=181\),
with \(a=15,q=11\), all common torsion is the single order-three
root (reciprocal root 48, forward root 132). This is a small
finite control just outside the exact window \(I_{165}\);
the dominant-prime hypothesis is not needed for the exact gcd.
At the unique corresponding \(181\)-adic root the lift is
313 modulo \(181^2\), and \(181 F_{27225}(313)\equiv73\cdot181\)
modulo \(181^2\). The valuation of the reduced resultant is exactly
one and that of the rational discriminant is \(2-27225=-27223\).
So this lower conductor actually gives an odd valuation, not just
a zero residue. See [the failure note](../failures/near-root-low-packet-remains.md)
for the independent exact checks. The gap estimate also does not treat composite
square roots without a dominant prime divisor. The first unresolved
obligation is to force a **negative** actual sign on the pointwise
set of surviving primes, or to force an odd full valuation by a
different route. Neither short prime abundance nor root-count
bounds alone give that sign.

## The surviving low conductor gives an infinite verified family

The same actual low packet can be isolated for unbounded Q3 degrees.
Take \(p=181\), \(B=27225\) and \(e\ge2\), and require
\[
 Bp^{e-1}\le n<(B+1)p^{e-1},\qquad n=s^2,\quad p\nmid s .
\]
This is still Band 150 at depth \(e\). Let \(F=11700\),
\(M=p^F-1\); all roots of the degree-149 harmonic polynomial
belong to \(\mathbb F_{p^F}\). The exact replay checks a degree
profile \(1,1,4,25,117\), one linear factor repeated, and for each
displayed factor of degree \(d\) checks divisibility by
\(X^{p^d}-X\). This gives the needed common field without relying
only on a library claim of irreducibility. Requiring
\(s\equiv165\bmod 2pM\) preserves oddness, \(p\nmid s\), divisibility
by 3, and the set of common nontrivial residue roots. In fact
\(n\equiv27225\bmod M\), and all orders of harmonic roots divide \(M\),
so the same unique order-three residue root occurs.

For the true order-three \(p\)-adic lift \(z\) of 132, we have
\(z^p=z\) since \(p\equiv1\bmod3\). Modulo \(p^2\), the terms
of \(p^eF_n(z)\) with exponent not divisible by \(p^{e-1}\)
vanish; substituting \(i=p^{e-1}j\) in the remaining terms gives
\[
 p^e F_n(z)\equiv pF_B(z)-p\equiv72p\pmod{p^2}.
\]
The subtraction is essential: the original constant is \(p^e\),
whereas the constant in \(pF_B\) is \(p\). Every other residue
root of \(S_n\) evaluates to a unit, so
\(v_p(\operatorname{disc}F_n)=1-e(n-1)\), which is odd.

There are bounded-gap exponents \(e\) for which the **entire**
interval \([Bp^{e-1},(B+1)p^{e-1})\) is inside strict Q3. At phase
zero this holds for \([B,B+1)\), with a strict margin; the rotation
by \(\log_2p\) is irrational and hence returns to a small open
neighborhood of phase zero with bounded gaps. For instance the
inverse translates of this neighborhood form an open cover of the
circle and have a finite subcover. The length of the interval of
possible \(s\) tends to infinity, so it meets the fixed class modulo
\(2pM\) for all sufficiently large such returns. This proves an
infinite family of actual nonsquares, with no conjecture about
prime values or unknown norm factors.

Two exact controls:
* At \(e=5,\ s=5405571,\ n=29220197836041\), the actual harmonic
  gcd modulo 181 again has only the forward root 132. The odd
  valuation is exactly \(-146100989180199\).
* An explicit 52,846-digit degree uses \(e=23406\). Take
  \(u=\lceil\sqrt{B p^{e-1}}\rceil\) and the smallest \(s\ge u\)
  with \(s\equiv165\bmod 2pM\); \(n=s^2\) lies below the stated
  upper endpoint and is in strict Q3 at dyadic exponent 175548.
  The checker verifies the inequalities as integers, without
  constructing the huge polynomial or relying on rounded logs.

## Verification

`python3 Yamamura/Research/check_near_root_torsion_gap.py --limit 10000`
(Python 3.12.16, SymPy 1.14.0) replays integer gap products and
exceptional prime-pair bounds, auxiliary linear constraints on
several simultaneous graphs, and independent exact gcd and actual
unit comparisons. The Lean research module verifies sorted prime
product uniqueness, injectivity of residue packing and its finite
cardinality bound, the simultaneous order relation and parameter
budget, the exponent thresholds, and small arithmetic controls.
The Stepanov counting argument and use of the short-prime theorem
are written proofs, not a Lean endpoint. Run
`python3 scripts/verify.py` with Lean/Mathlib 4.36.0.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.NearRootTorsionGap` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.NearRootTorsionGap` compiles under Lean 4.36 and is kernel-checked: residue-product packing, narrow-interval modular injectivity, the residue pair budget, conductor graph degree constraints, and folded lift arithmetic. Registered as graph node `near-root-torsion-gap-input`. Prime distribution, actual norm linkage, and the infinite-family construction remain unformalized.
