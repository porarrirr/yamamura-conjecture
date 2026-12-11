# The complementary saturated short-row cut

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7603846143), [#554](https://github.com/porarrirr/yamamura-conjecture/pull/554), [#557](https://github.com/porarrirr/yamamura-conjecture/pull/557), [#619](https://github.com/porarrirr/yamamura-conjecture/pull/619). Mathematical research; target/exploration. No target, graph, route, toolchain, workflow or verifier edits.

## Exact additional exclusion

Write \(b=tq+r,\ 0\le r<t\), and let \(1\le q<t\), \(p>b\) prime. If \(r=t-q+1\), **no** \(y\) in any field of characteristic \(p\) satisfies all clipped harmonic equations
\[
  \sum_{j=0}^{q-1}\frac{y^j}{i+tj}
    + [i\le r]\frac{y^q}{i+tq}=0\quad(1\le i\le t).
\]
The missing term is not evaluated on a short row. This is the opposite boundary from #619's \(r=q\), and is unbounded in the relative length. Combining the two results, a potential mixed system with \(q<t\) must now have \(t-q+2\le r\le q-1\).

For a root \(x\) of the actual harmonic band \(H_b(X)=\sum_{j=1}^b X^j/j\) satisfying \([K(x):K]=t\), \(x^t\in K\), where \(K\) is any characteristic-\(p\) base field, the displayed equations follow by expanding in the basis \(x,\ldots,x^t\) (a degree-\(t\) root has \(x\ne0\)). For odd \(t\ge3\), such a root must now obey \(2b\ge t^2+4t+1\). This is a support restriction at the leading digit; it is **not** existence of a non-square local class.

## Exact proof at arbitrary length

Set \(m=q-1\), so \(r=t-m\) and \(b=t(m+2)-m\). If \(t\ge 2m+1\), then \(r\ge q\), so there are at least \(q+1\) long rows. The long rational numerator has degree at most \(q\) and has nonzero value at its pole \(0\), while all these rows would give distinct zeros. Thus only \(m+2\le t\le2m\) needs consideration. Cases \(m\le4\) are the six \((m,t)=(2,4),(3,5),(3,6),(4,6),(4,7),(4,8)\). For each, the exact gcd of resultants against the first cleared row has all prime factors at most \(b\). The replay verifies these integers, so this is exhaustive in \(p\).

For \(m\ge5\), the short rows are the \(m\) consecutive integers \(t-m+1,\ldots,t\). Their rational numerator
\[
 Q(X)=D(X)\sum_{j=0}^m\frac{y^j}{X+tj},\qquad
 D(X)=\prod_{j=0}^m(X+tj)
\]
therefore is \(CP(X)\), where \(P(X)=\prod_{j=0}^{m-1}(X-t+j)\); it is not identically zero since \(Q(0)=t^m m!\ne0\). Put \(L=t(m+1)\), \(V(X)=D(X)/X\), \(\lambda=C^{-1}\). The rational identity for the difference of the short sum and \(y\) times its \(t\)-shift telescopes to \(1/X-y^{m+1}/(X+L)\). After clearing denominators and comparing the highest coefficient it gives
\[
 (X+L)P(X)-yX P(X+t)
       =(L\lambda+(1-y)X)V(X).                    \tag{1}
\]
This is a polynomial identity, not evaluation at artificial poles. In particular \(1-y^{m+1}=C(1-y)\), whether or not \(y=1\).

Let \(e_j\) be the elementary symmetric coefficient of \(0,\ldots,m-1\), with \(e_0=1\), and let \(c_j=e_j+me_{j-1}\) for \(j\ge1\), \(c_0=1\). Define \(a_j=\sum_{i=0}^j e_i\binom{m-i}{j-i}(-t)^{j-i}\). They are the degree-indexed coefficients of \(P(X+t),V(X)\) after removal of \(t^j\), and \(P(X)\), respectively. The row from coefficient \(X^{m+1-j}\) in (1) is
\[
  \big[t^j c_j-e_j,\; -L t^{j-1}c_{j-1},\; a_j+L a_{j-1}-t^j c_j\big].
\]
These rows annihilate \((y,\lambda,1)\). All entries \(j=1,\ldots,6\) are available, including the constant coefficient at \(m=5,j=6\), where the degree-\(-1\) terms are zero. The polynomial extensions by Newton identities and power sums only divide by primes \(\le7\) in this range. For \(k=3,4,5,6\), multiply determinant of rows \((1,2,k)\) by \(192,5760,138240,5806080\) respectively and divide by \(-m^2t^2(m+1)\prod_{i=1}^{k-2}(m-i)\). All factors divided out are units since \(m\ge5\) and \(p>b\). The resulting integer polynomials \(M_k\) vanish.

The exact verifier shows these two integer polynomial ideal memberships:
\[
\begin{split}
 69120\, t(t-1)(t+1)^2(7t+2)&\in (M_3,M_4,M_5,M_6),\\
 276480\, (t+1)(270m+413t^3+405t^2-548t-270)&\in (M_3,M_4,M_5,M_6).
\end{split}
\]
It uses a fixed \(122\)-row, \(190\)-column matrix of all monomial multiples of \(M_3,\ldots,M_6\) to total degree 18. Hermite normal form yields candidate rows; the final multiplication of explicit **integer** row coefficients by the original matrix verifies both identities. It also verifies the normalized determinant identities by multiplication and the power-sum polynomials by finite differences. Thus no positive-characteristic inference rests on a rational Gröbner basis, a rank guess, or an unverified reduction. The two multipliers have only the prime factors 2, 3, 5.

Since \(p>b\), both scalars and \(t,t-1,t+1\) are units here; so \(7t+2=0\), and \(B=270m+413t^3+405t^2-548t-270=0\). The identity
\[
  7B-630(3m-1)=7(7t+2)(59t^2+41t-90)
\]
gives \(3m-1=0\) in the field, impossible because \(0<3m-1<p\), using \(t\ge m+2\) and \(b=t(m+2)-m\). This proves the cut.

## Digit bound and actual harmonic control

Too many short rows rule out \(r\le t-q\), too many long rows rule out \(r\ge q+1\), and #619 rules out \(r=q\). The complementary result now leaves \(t-q+2\le r<q\). Therefore \(2q\ge t+3\), and \(2b=2tq+2r\ge 2(t-1)q+2t+4\ge t^2+4t+1\). When \(q\ge t\), \(b=t^2\) is excluded by the short numerator and \(b\ge t^2+1\) suffices for \(t\ge5\). For \(t=3\), the only smaller possibility is \(b=10\). The two first-row resultants have gcd \(484=4\cdot11^2\); mod 11 the common gcd is \(Y-1\). Hence any such harmonic root has \(x^3=1\), so has degree at most 2 over its base, a contradiction to relative degree 3. In particular one cannot erroneously claim that the **row equations** for that \(b=10\) never have a common zero.

Actual anchor: \(t=127,m=81,p=11177,b=10460\), with the strict-Q3 degree \(n=120852057^2=14605219681131249\), \(K=53\), leading \(p\)-adic depth 3. Here \(127\mid120852057\), and the order of \(p\bmod127^2\) is 127, while \(p\equiv1\bmod127\). Thus at conductor \(127^2\) the base is split and the relative length is exactly 127. That harmonic factor is absent from the leading band; the last row is also coprime to \(\Phi_{127}\) by an independent modular gcd. No full discriminant classification is claimed for the anchor.

Replay with \(\texttt{python3 Yamamura/Research/check_saturated_short_cut.py}\) (Python 3.12.16, SymPy 1.14.0, python-flint 0.9.0; 3.61 s, 90,068 KiB), \(\texttt{python3 -m unittest discover -s tests}\) and \(\texttt{python3 scripts/verify.py}\). Lean checks the field-identity implication, contradiction modulo \(p\), mixed digit inequality and numerical anchor. The integral certificate, small prime-support ledgers, harmonic base expansion, and transfer to a norm are replayable exact arithmetic and written arguments, not all Lean declarations.

**First residual goal:** for one more unsaturated short row the numerator has one undetermined linear factor. Eliminate its coefficients jointly with \(y,\lambda\) without using rank alone. Fully split sectors, higher leading digits, and existence of a surviving nonsquare witness for each degree are unaffected by the present cut.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.SaturatedShortCauchyCut` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.SaturatedShortCauchyCut` compiles under Lean 4.36 and is kernel-checked: the arithmetic cut, short boundary nonvanishing `0<3m−1<p`, the stronger mixed bound `2b≥t²+4t+1`, and the strict-Q3 anchor behind the complementary saturated band exclusion. Registered as graph node `saturated-short-cauchy-cut-input`. The numerator argument, moment-ideal equalities, and norm transfer remain unformalized.
