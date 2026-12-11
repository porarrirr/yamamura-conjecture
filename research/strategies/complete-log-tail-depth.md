# Exact tail-depth selection in the complete-log leading band

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7634835240)),
[#678](https://github.com/porarrirr/yamamura-conjecture/pull/678) (where
the complete-log reciprocal compression vanishes identically), and
[#679](https://github.com/porarrirr/yamamura-conjecture/pull/679) (two
digits **above** degree). Mathematical research / exploration, not a
change to the target, route, proof graph, toolchain or verifier.

We use \(\ell_i(Z)=\sum_{j=1}^{p-1}Z^j/j^i\) for the finite
polylogarithms, retaining integral lifts of the coefficients when
working modulo \(p^2\) or \(p^3\). For background on those polynomials
see [Avitabile and Mattarei](https://doi.org/10.1017/S0017089520000026).
The digit-tail identities below are derived directly.

## A uniform test at every depth

Let \(p\) be odd, \(N\) odd, \(p\nmid N\), and
\[
 M=p^{a+1},\qquad N=M-g,\qquad 1\le g\le p^a.
\]
This is exactly the leading band \(p-1\). Write \(A(x)=p^aF_N(x)\).
For \(x\ne1\) an \(N\)-th root of unity, work in its unramified
\(p\)-adic extension, with residue degree \(r\). All exponents and
reductions below also make sense at any fixed Teichmüller root of
unity with residue different from 0 and 1, whether or not one has yet
imposed its eligibility \(x^N=1\).

At \(1\le h\le a\), put \(u=a-h+1\),
\(m_h=\lfloor(g-1)/p^u\rfloor\), and \(z=x^{p^u}\). Then
\[
 A(x)\equiv \sum_{j=1}^{p^h-1-m_h}\frac{p^{h-1}}j z^j
 \pmod {p^h}.                                                     \tag{1}
\]
Indeed the constant \(p^a\) is zero modulo \(p^h\), terms at
exponents not divisible by \(p^u\) vanish, and the remaining
ones give exactly (1). The truncation follows from
\(\lfloor(M-g)/p^u\rfloor=p^h-1-m_h\).
The leading reduction is \(\ell_1(x^{p^a})\).

For each fixed prefix \(m_{h-1}\), vary the final digit
\(d=0,\ldots,p-1\) of \(m_h=pm_{h-1}+d\). On a prefix with depth
at least \(h-1\), the divided reduction of (1) modulo \(p\) changes
from \(d-1\) to \(d>0\) by
\[
                      \frac{\bar z^{\,p^h-pm_{h-1}-d}}{d}.        \tag{2}
\]
This comes from the single term removed at \(p^h-pm_{h-1}-d\),
whose denominator is \(-d\bmod p\). If two digits a distance
\(D>0\) apart give zero, their difference is (after a nonzero
monomial is removed) a polynomial in \(\bar z\), of degree \(D-1\)
with nonzero constant term. The residue field degree of \(\bar z\)
is still \(r\), so \(D\ge r+1\). Therefore there are at most
\(\lceil p/(r+1)\rceil\) zero children per prefix, and at most
\(\lceil p/(r+1)\rceil^{h-1}\) depth-\(\ge h\) prefixes for a
fixed leading singular point. These are upper bounds; no zero
child is promised. They count prefixes of the actual normalized
critical value, not roots of a stationary approximation.

If the total residue degree of the leading singular packets is
even, but exactly one packet of **odd** residue degree proceeds
to depth \(\ge2\) for a specified second digit, then any third
digit making that packet have exact depth two gives odd full
valuation. At least \(p-\lceil p/(r+1)\rceil\) third digits do so,
provided \(a\ge3\). More generally, if the sum of the residue
degrees of the surviving packets is odd, a union bound with
\(\sum_i\lceil p/(r_i+1)\rceil<p\) guarantees a third digit that
makes them all have exact depth two. In either case the leading
packet and eligibility conditions must first be checked for the
actual \(N\).

## A short formula for the first two nontrivial digits

In precision two set \(z=x^{p^{a-1}}\), \(w=z^p\), \(\tau=z^{p^2}\),
\(e=\lfloor(g-1)/p^{a-1}\rfloor\), and
\(L_e(U)=\sum_{j=1}^e U^j/j\). At any leading singular point,
\[
 A(x)\equiv\ell_1(w)+p\tau L_e(z^{-1})\pmod {p^2}.                \tag{3}
\]
To see this, the full middle block with indices prime to \(p\)
has mod-\(p\) sum \(\ell_1(z)\sum_{k=0}^{p-1}z^{kp}=0\).
Each omitted term with index \(p^2-j\) contributes
\(+p\tau z^{-j}/j\). Inversion gives the exact weighted trace
\[
 \frac{A(x)+\tau A(x^{-1})}{p}\equiv
  -\ell_2(w)+L_e(z)+\tau L_e(z^{-1})\pmod p.                     \tag{4}
\]
Here \(\ell_1(w)+w^p\ell_1(w^{-1})\equiv-p\ell_2(w)\pmod{p^2}\)
follows by pairing \(1/j+1/(p-j)\). Thus at \(e=0\) a *necessary*
condition for both inverse points to reach depth two is
\(\ell_1(w)=\ell_2(w)=0\bmod p\). The same rule excludes depth
two at an inverse-stable Frobenius orbit when the right side is
nonzero; the conjugate valuations at such an orbit are equal.
It makes no such assertion for inverse points in separate orbits.

In precision three use \(z=x^{p^{a-2}}\), \(w=z^p\), \(v=w^p\),
\(\tau=v^p\), and \(m_3=pe+f\). Define
\(S_p(V)=\sum_{k=0}^{p-1}V^k\) and \(T_p(V)=\sum_{k=0}^{p-1}kV^k\).
Then, at any leading singular point,
\[
 \begin{split}
 A(x)\equiv{}& \ell_1(v)+p S_p(v)\ell_1(w)-p^2 T_p(v)\ell_2(w)\\
             &+p\tau L_e(w^{-1})+p^2\tau z^{-pe} L_f(z^{-1})
                   \pmod{p^3}.                                 \tag{5}
 \end{split}
\]
There are only sums of length at most \(p\); in particular it does
not take \(p^3\) coefficients to find the third digit. For the middle
block write \(j=kp+r\) with \(1\le r<p,\ 0\le k<p\), and use
\(1/(kp+r)\equiv1/r-kp/r^2\bmod p^2\). This gives its first two
terms in (5); removing the last \(e\) omissions gives its positive
tail. The completed fine block vanishes modulo \(p\) as it contains
\(\ell_1(z)\). Its omitted \(pe+f\) indices give
\(\tau(\ell_1(z^{-1})\sum_{k=0}^{e-1}z^{-pk}+z^{-pe}L_f(z^{-1}))\).
The entire completed part of the tail is also zero by the finite
log inversion identity at a leading singular point. This leaves the
last term in (5). In the split case all three Teichmüller powers
are \(z\), so \(S_p(z)=1\) and \(T_p(z)\equiv z/(1-z)\pmod p\).
Formula (5) has been checked independently in split and nonsplit
unramified quotients.

## Full discriminant: twenty recurring strict-Q3 families

For the first five primes below require \(N=s^2\) with \(s\) odd,
\(d\mid s\) and \(\gcd(s,pB)=1\); \(B=1\) imposes no extra
restriction. The factor replays show that the set of nonidentity
singular points then consists precisely of the indicated number
\(L\) of split roots. Every other nonsplit irreducible factor has
even order or has order divisible by \(B>1\). For the last prime use
the separate eligibility test below. At each listed \(e\) exactly
one split root survives to depth \(\ge2\), and \(f=0\) makes it have
depth exactly two. Thus the normalized product valuation is \(L+1\).

| \(p\) | \(d\) | \(B\) | \(L\) | Second digits \(e\) with the odd valuation at \(f=0\) |
|---:|---:|---:|---:|:---|
| 59 | 29 | 1 | 8 | 15, 23, 37, 49, 54 |
| 83 | 41 | 23 | 4 | 6, 28, 42, 56, 59, 72 |
| 179 | 89 | 37 | 4 | 53, 64, 127, 143 |
| 419 | 209 | 3 | 4 | 258 |
| 443 | 221 | 5 | 4 | 55, 103, 432 |
| 3511 | 1755 | see below | 2 | 2256 |

At \(p=3511\) the odd-order Wieferich pair \(2,2^{-1}=1756\) has
both \(\ell_1=\ell_2=0\bmod p\). The exact gcd of the leading
logarithm with \(X^{1755^2}-1\) is \((X-1)(X-2)(X-1756)\).
Use either the exact same gcd at the actual \(N\) or the sufficient
condition \(s\equiv1755\bmod 2p\,\operatorname{lcm}_{1\le i<p}(p^i-1)\),
which preserves every possible leading-factor order test.
At \(e=2256\), \(2\) goes to depth two (third digit 3500 at \(f=0\))
while \(1756\) stops at depth one (second digit 2194).
For example \(s=533475406885216185,\ a=9\) has that exact gcd and
strict-Q3 location. This is an actual odd valuation, not just a
failure of the \(\ell_2\) gate.

For reference the other strict-Q3 roots \(s\) at the first second
digit in each row, with \(f=0\), are \(5479580015,3937321471,
32866893734671,30799008911,359053881807283\), respectively.
The proof does not require constructing any polynomial of degree
\(s^2\). Since \(p\nmid N\),
\[
 v_p(\mathrm{disc}\,F_N)=\sum_{x^N=1,\ x\ne1}v_p(A(x))-a(N-1).
\]
The omitted factor \(N\) in the critical-product formula is a
\(p\)-unit; \(N-1\) is even. The even leading count plus the one
additional depth gives actual odd full valuation with no possible
angular or cross-conductor cancellation.

For each row and admissible \(e,f\), the gap defines a box
\[
 1-\frac{pe+f+1}{p^3}\ \le\ \frac{N}{p^{a+1}}\
                     <\ 1-\frac{pe+f}{p^3}.
\]
For fixed \(p,e,f\) there are infinitely many \(a\) with that whole
box strictly inside Q3: \((a+1)\log_2 p\bmod 1\) is dense, and
the box is shorter, on the logarithmic scale, than Q3. Its square
root interval tends to infinite length, so it eventually contains
members of an odd eligible congruence class for \(s\). This proves
twenty explicit infinite families with \(f=0\); (2) in fact guarantees
at least \((p-1)/2\) third digits in every listed row. There is no
claim that these boxes contain all Q3 degrees.

## Replay and next obligation

Run `python3 Yamamura/Research/check_complete_log_tail_depth.py`,
`python3 -m unittest discover -s tests`, and
`python3 scripts/verify.py` from the repository root. The arithmetic
uses Python 3.12.16, python-flint 0.9.0 and SymPy 1.14.0. The verifier
checks polynomial factor products and Rabin tests for the five
smaller primes, exact order filters, two independent coefficient
evaluations, all twenty boxes, the actual gcd and odd order at
3511, and the sample square degrees. Lean checks the coefficient
pairing, the nonzero increment, the minimum-polynomial spacing
inequality and odd-valuation parity, all six anchor boxes,
primalities, and the complete eight second-digit values at
\(p=59,e=15\). The polynomial block expansion, unramified
residue-degree application and irrational rotation are written
proofs; the full finite-field replays are external exact checks.

**First unresolved goal:** a uniform \(N\)-dependent witness for
each prescribed strict-Q3 odd square without assuming it lies in
any given complete-log box. The failure note proves that complete-log
witnesses at primes growing as a positive power of the root cannot
alone cover a positive proportion of all roots.
