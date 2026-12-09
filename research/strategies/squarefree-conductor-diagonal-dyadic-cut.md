# Squarefree-conductor diagonal dyadic cut

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7562021022)),
#465/#466/#467/#469. Mathematical research, target/exploration.
This really extends the auxiliary field: 2 can be inert in both local
cubic fields but split in an appropriate diagonal cubic subfield.

## 1. Exact vector at composite squarefree conductor

Let \(n=s^2>1\) be odd in Q3, and \(f>1\) squarefree with \(f\mid n\)
and \((f,3)=1\). Let \(E\subset\mathbb Q(\zeta_f)\) be odd-degree with
2 completely split, \(C=\operatorname{Gal}(E/\mathbb Q)\), and denote
the class of a unit \(a\bmod f\) by \([a]\).
As in #465, use the actual
\[
  A_d=L F_n(\zeta_d),\quad V_d=A_d\overline{A_d},
  \quad R_d=N_{K_d^+/\mathbb Q}V_d,\quad L=\operatorname{lcm}(1,\ldots,n).
\]
Define
\[
 T=\prod_{f\mid d\mid n}N_{K_d^+/E}V_d
 \prod_{\substack{d\mid n,\ d>1\\f\nmid d}}R_d.
\]
This is totally positive and the rational norm has exactly the
discriminant squareclass since \([E:\mathbb Q]\) is odd.
This definition works even if \(E\) has a proper divisor of \(f\)
as conductor; no assumption on the factors treated as scalars is needed.

For \(2^k=M\) and \(z=\zeta_d^{M/4}\), the exact Q3 harmonic
congruence from #465 gives \(V_d\equiv
1+4(z^3+z^{-3}+z^4+z^{-4})\bmod8\).
The real first digit transports to \(E\) by the sum of the two
full cyclotomic traces at exponents 1 and 3: take the trace
of each conjugate pair, then drop the powers of 2 acting
trivially on \(E\). For \(f\mid d\), if any \(q\mid f\) occurs to
exponent at least 2 in \(d\), both traces vanish by first tracing
over \(K_d/K_{d/q}\), since \(q\nmid 1,3\).
For \(d=fm\), \((m,f)=1\), the trace at exponent \(j\) now equals
\[
 c_m(j)\eta_{[j m^{-1}]},\qquad
 \eta_g=\sum_{a:[a]=g}\zeta_f^a,\qquad j=1,3.
\]
This follows from \(\zeta_{fm}=\zeta_f^{m^{-1}}\zeta_m^{f^{-1}}\)
and the CRT product of the two trace groups. Here \(c_m\) is the
Ramanujan sum, and inverses in the CRT are in their respective rings.

Rational scalar factors contribute zero total digit. Indeed
\(\sum_{d\mid n}c_d(j)=n\,1_{n\mid j}\) for \(j=1,3\).
Also \(\sum_{f\mid d\mid n}c_d(1)=\sum_{f\mid d\mid n}c_d(3)\):
the local factor at \(q\mid f\) is \(-1\) for each exponent \(j\);
at any unrestricted prime \(r\ne3\) its factor is the same for the
two exponents. At 3, if present in \(n\), both unrestricted factors
are zero because its exponent in the square \(n\) is at least 2.
The omission of \(d=1\) does not change the equality.

For the remaining \(m\)-sum, the exponents 0,1 survive modulo 2
at \(r\ne3\) outside \(f\); at 3 the surviving exponents are
0,1 for \(j=1\) and 0,2 for \(j=3\). The usual \((1+g^{-1})+
g(1+g^{-2})=1+g\) for \(g=[3]\) now gives
\[
 \tau(T)=(1+[3])
 \prod_{\substack{r\mid n,\ r\ {\rm prime}\\r\nmid 3f}}
 (1+[r^{-1}])\,\eta_1
 \quad\text{in the dyadic splitting vectors}.
\]

The period independence here is not the prime-conductor
degree argument applied directly to \(\Phi_f\). For each prime
\(q\mid f\), the functions \(x\mapsto x^a\) with \(1\le a<q\)
are independent on the primitive \(q\)-th roots over
\(\overline{\mathbb F}_2\): a relation would be a multiple of
\(\Phi_q\) of degree at most \(q-1\) with zero constant coefficient.
By CRT, primitive roots of order \(f\) correspond to tuples
of primitive \(q\)-th roots, and exponent functions for units
mod \(f\) correspond to tensor products of the independent
families (multiplication by the CRT inverse only permutes
each coordinate). These are independent, so summing over
disjoint nonempty cosets keeps independence. Each period's
value is in \(\mathbb F_2\) at dyadic places because 2 splits
in \(E\). Thus the period basis is again regular after mod-2
reduction. In degree three the displayed vector is nonzero
exactly when \([3]\) and all the indicated extra degree-prime
classes are nontrivial. The tensor and fibre-injectivity steps
are separately checked in Lean.

## 2. Diagonal cubic field of conductor 91

For \(q=7,r=13\) take their cubic characters indexed by the generators
3 and 2, respectively. Use the **sum** of the two cubic labels
as the quotient of \((\mathbb Z/91)^\times\).
The resulting cubic field \(E\) is real, of conductor 91
(nontrivial character at both primes), and 2 splits in \(E\):
its two nontrivial local labels cancel. Each individual cubic
field fails to split 2. The class of 3 is 2, as is that of 5.
Thus for the actual \(n=455^2\) the dyadic period digit is
\((1+X^2)(1+X)\eta_1=(X+X^2)\eta_1\) in
\(\mathbb F_2[X]/(X^3-1)\). Its prime factors \(5,7,13\)
cannot supply the original prime-conductor cubic cut.

The exact period-basis multiplication matrix of
\(\gamma=-3\eta_1-3\eta_X-2\eta_{X^2}\) has absolute determinant
8 and basis Gram determinant \(91^2\).
Modulo 2 the latter is a basis and the period dyadic place
vectors are the three coordinate vectors. Thus \(\gamma\)
has valuation three at one dyadic place and zero elsewhere;
its conjugates have distinct single-place supports.
In their order the dyadic digit is \((1,0,1)\), and the three
ratio contrasts for \(\beta_j=\sigma^j\gamma/\sigma^{j+1}\gamma\)
are \((1,1,0)\).

The Hilbert reciprocity mechanism of #465 applies verbatim:
at an odd place the symbol of \(T,\beta_j\) is the unit residue
character of \(\beta_j\) to valuation \(v(T)\); at an odd nonsplit
rational prime the two conjugate unit residues give the same
character, since there is only one place of \(E\). At dyadic
places the unramified character evaluates the displayed contrast.
At infinity \(T\) is positive. The independent dyadic supports
also show \(E(\sqrt{\beta_0},\sqrt{\beta_1},\sqrt{\beta_2})\)
has Galois group \(A_4\) over \(\mathbb Q\); all detected odd
rational primes have involution Frobenius there.

An active prime on any odd labelled column also has odd residue
degree in the corresponding conductor field, since it splits in
\(E\). Hence its orders mod 7 and mod 13 are odd. The only reduced
classes mod 91 compatible with this and splitting in \(E\) are
\(1,16,74\), an exact Lean computation. In these classes
the involution-Frobenius pool has density \(1/32\), not a pointwise
existence claim by density: the compositum with \(K_{91}\)
is the fibre product over \(E\), the maximal abelian subextension
of \(A_4\). It has order \(12\cdot72/3=288\); the three
admissible classes each pair with the three involutions.
Existence below follows by reciprocity and exhaustion, not Chebotarev.

## 3. Pointwise above-degree obligation at \(n=455^2\)

The complete below-degree contrast is \((1,0,1)\).
To replay it, the odd primes dividing \(n\) are either ramified
or inert in \(E\), so none contributes. For \(p\nmid n\)
splitting in \(E\), discard even residue degree on either
of 7,13. For each remaining odd \(p\le n/2\), the normalized
first band is a monomial multiple of
\(H_m(X)=1+X/2+\cdots+X^{m-1}/m\),
where \(m=\lfloor n/p^e\rfloor\) and \(p^e\le n<p^{e+1}\).
Frobenius to the power \(e\) permutes the possible critical roots.
An exact gcd with \(X^n-1\) tests every conductor simultaneously.
Only odd residue-degree factors of conductor divisible by 91
contribute; the scalar factors give trivial product for each ratio.
Primes \(n/2<p\le n\) are in the monomial band \(m=1\).

The 825 eligible gcds find four contributing linear roots.
The entries are rational prime, conductor, root mod \(p\), cubic
label, normalized depth-one digit, and the three ratio bits:

| \(p\) | \(d\) | root | label | digit | ratio bits |
|---|---|---|---|---|---|
| 3823 | 637 | 278 | 2 | 423 | (1,0,1) |
| 4733 | 1183 | 1296 | 2 | 1884 | (0,0,0) |
| 15289 | 91 | 6728 | 0 | 7385 | (1,0,1) |
| 82811 | 41405 | 82809 | 0 | 34232 | (1,0,1) |

The parity sum is \((1,0,1)\), so the above-degree residual
is \((0,1,1)\). Hence for each of the last two contrasts some
actual rational \(p>n\) has a nonzero signed contribution.
The two primes might coincide. Under a square rational
discriminant at any such selected prime, exactly two cubic
places are odd with opposite ratio character. This is not
an unconditional odd rational valuation, nor yet a negative
normalized angular unit. The extension gives an above-degree
actual signed support theorem when neither individual prime
factor field provides one from the dyadic cut.

For contrast, [a second actual diagonal field](../failures/diagonal-signed-pair-local-square.md)
has a signed above-degree pair with square total normalized unit.
Thus the diagonal cut also rules out relying on angular rescue
for every column it selects. That degree is independently
nonsquare at 11.

Replay: python3 Yamamura/Research/check_diagonal_cubic_dyadic.py
(using SymPy and python-flint); lake exe cache get;
python3 -m unittest discover -s tests; python3 scripts/verify.py.
No complete proof or new verified degree frontier is claimed.
The next obligation is to force an unpaired or angular witness
from the joint prime- and composite-conductor cuts, or a different
universal argument.

## Lean verification status

`Yamamura.Research.DiagonalCubicDyadic` compiles under Lean 4.36 and is kernel-checked: separating evaluation families are closed under CRT tensor products and disjoint nonempty fibre sums — the squarefree-conductor tensor independence core, plus exact residue classes and the explicit square root. Registered as graph node `diagonal-cubic-dyadic-input`. Cyclotomic and class-field identifications remain unformalized.
