# An exact two-trace odd-valuation band at 11

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7565903327)),
#396/#479/#485/#486. Mathematical research, exploration.
This is an actual odd-valuation witness **with** a collision, and
an unbounded family, not an assertion for every odd square.

## 1. Collapse all eligible residue orbits to a leading band

For an odd prime \(p\nmid n\) let \(a=\lfloor\log_p n\rfloor\).
Let \(1\le k\le a\) and \(C=\lfloor n/p^{a-k+1}\rfloor\).
For any \(n\)-th root of unity \(z\) in an unramified splitting
completion, termwise in the convergent local ring,
\[
 p^a F_n(z)\equiv
 T_{p,k,C}\bigl(z^{p^{a-k+1}}\bigr)\pmod{p^k},
 \qquad
 T_{p,k,C}(X)=p^{k-1}\sum_{j=1}^{C}\frac{X^j}{j}.
\]
Indeed the constant disappears, and coefficients of all indices
not divisible by \(p^{a-k+1}\) disappear. For the remaining indices
substitute \(p^{a-k+1}j\). The polynomial on the right is integral
over \(\mathbb Z_p\), since \(C<p^k\). Raising \(z\) to the indicated
\(p\)-power is unramified Frobenius. The values are therefore
equal in valuation truncated at \(k\) to those of \(T_{p,k,C}(z)\),
even if the root is nonsplit.

At depth one the eligible geometric roots are the nonzero,
nonidentity roots of \(\sum_{j=1}^{D}X^j/j\) over \(\mathbb F_p\)
whose orders divide \(n\), where \(D=\lfloor n/p^a\rfloor\).
This first polynomial has degree at most \(p-1\).
At greater depth one can compute the depth for each eligible orbit
and sum with its residue multiplicity; this tracks **all** competing
traces, not just one convenient factor. If all marked valuations
are below \(k\), the whole normalized resultant valuation at \(p\)
is determined. Multiplying by the unit \(L/p^a\) then gives the
valuation of the resultant with \(A=LF_n\).

In particular, a fixed \(p\) cannot give such a prime-divisor
witness for arbitrary prime-base square degrees \(q^2\) with \(q\)
large: for \(q\ne p\) every eligible nonidentity root would have
order \(q\) or \(q^2\), but the possible orders at that fixed \(p\)
divide some \(p^f-1\) with \(f\le p-2\), after removing the
zero root. This is one reason not to replace the global target by
a list of fixed-prime bands.

## 2. Complete tame leading-digit-9 band at 11

Assume \(11\nmid n\), \(n\) odd, and
\[
 a=\lfloor\log_{11} n\rfloor\ge3,\qquad
 9\cdot11^a\le n<10\cdot11^a.
\]
The only eligible roots are \(3,9\), and precisely when \(5\mid n\).
In fact over \(\mathbb F_{11}\) the short log factors as
\[
 5X(X+2)(X+8)g(X),\qquad
 g=X^6+9X^5+10X^4+5X^3+3X^2+5X+4.
\]
The direct modular identity \(X^{442890}\equiv-1\pmod g\) rules out
all roots of \(g\) at odd order, with no irreducibility hypothesis.
The roots \(3,9\) both have order 5 and they are not reciprocal,
so they give two distinct active real trace roots, each of
residue degree one. The inverse traces do not add other active
embeddings. The ordinary resultant \(\operatorname{Res}(\Psi_n,A)\)
sums exactly these two depths.

Set \(C=\lfloor n/11^{a-2}\rfloor\), in \([1089,1209]\).
Their signed (in this case already split) primitive depths are
\[
 \begin{array}{c|c|c}
 C & \text{depths at }3,9 & v_{11}(\operatorname{Res}(\Psi_n,A))\\\hline
 [1155,1165]\setminus\{1159\}\text{ or }[1199,1209]\setminus\{1203\}
       &(1,2)&3\\
 1159\text{ or }1203\ (a\ge4)&(1,3)&4\\
 \text{all others}&(1,1)&2
 \end{array}
\]
If \(5\nmid n\), the valuation is zero throughout the leading-digit
band. The two exceptional cutoffs at \(a=3\) are not included
in the fourth-depth assertion.

The exact third-depth certificate uses the fifth roots 124 and
735 modulo \(11^3\). For each cutoff accumulate the coefficients
\(11^2/j\) modulo \(11^3\) after removing powers of 11 and evaluate
at those roots. The 20 positive rows are exactly the stated two
ranges with the two exceptions removed. The two exceptions split
into 22 fourth-depth subcutoffs; each has profile \((1,3)\).
For instance the residues for \(C=1202\) are 1023 and 242
modulo 1331, of valuations 1 and 2 respectively.

## 3. Odd-square consequences and the rank-2 obligation

For an odd square \(n\), \(\operatorname{Disc} F_n\) has the same
rational squareclass as \(\operatorname{Res}(\Psi_n,A)\): this follows
from \(F_n'=\Psi_n\), leading coefficient \(1/n\), and the square
prefactors \(n\) and \(L^{1-n}\). Thus every odd-square \(n\) with
\(5\mid n\) in a positive band above is proved nonsquare, in
particular when it belongs to Q3. The actual degree
\(13225=115^2\) lies in Q3, has \(a=3\) and \(C=1202\), and
is a genuine instance with exactly two active geometric traces,
depths 1 and 2. A test that discards every prime with a collision
necessarily discards the valid witness 11 at this degree. This does
**not** say that the degree has no other, singleton witness.

Each of the 20 positive cutoffs supplies infinitely many such Q3
odd squares. Fix \(C\) and consider
\([C\cdot11^{a-2},(C+1)\cdot11^{a-2})\).
As \(\log_2(11)\) is irrational, for infinitely many \(a\)
its left endpoint has normalized binary ratio between 1.55
and 1.65. The interval's relative width is \(1/C\), so the
whole interval is inside Q3 for those \(a\). Its square-root
interval length tends to infinity and therefore contains
an integer \(s\equiv5\pmod{110}\) for all sufficiently large such
\(a\). Then \(s^2\) is odd, divisible by 5 but not 11, and meets
the band. The choice can be made separately for every positive
cutoff; this is an infinite family per cutoff without checking
each degree.

Run `python3 Yamamura/Research/check_eleven_two_trace_band.py` with
python-flint 0.9.0. It checks the finite-field factor and order
identity, all 121 third-depth cutoffs, all 22 exceptional subcutoffs,
and the two depths by direct iteration through the actual degree
13225. The ordinary proof above is not claimed fully formalized.
The remaining target is an all-degree odd witness or another global
obstruction, including prime squares that this fixed prime cannot see.

## Lean verification status

`Yamamura.Research.ElevenTwoTraceBand` compiles under Lean 4.36 and is kernel-checked: the complete 121-row depth-three valuation table (`profile_checked`), the characteristic-11 marked order-5 root classification including the no-odd-torsion converse for the sixth-degree residual factor, and the binary band arithmetic at n = 115². Registered as graph node `eleven-two-trace-band-input`. General normalization and infinite-family arguments remain paper proofs.
