# Full odd-prime wild staircase and eventual tower periodicity

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7571798657)), [#58](https://github.com/porarrirr/yamamura-conjecture/pull/58), [#118](https://github.com/porarrirr/yamamura-conjecture/pull/118), [#131](https://github.com/porarrirr/yamamura-conjecture/pull/131), #396, #481, #505. Mathematical research, exploration. The pure identity staircase was already known by a binomial Taylor argument (#58/#118). The mixed exact formula and period-four bound were already proposed in #131. This PR formalizes its outstanding residue-polynomial leading-order trichotomy and the parity arithmetic, supplies an independent direct reciprocal-sum proof of the comparison, and sharpens the tower criterion by identifying the exact two-step change even with zero limits. It does not force a nonsquare local class for each degree.

## Formula

Write \(n=Np^a\), \(a\ge1\), \(N\) odd, \(p\nmid N\), \(p\) odd, \(h=\lfloor\log_p N\rfloor\), \(A=p^{h+a}F_n\). Let \(\xi\) range over all tame \(N\)-th roots in the unramified closure of \(\mathbb Q_p\), \(t_\xi=v_p(A(\xi))\) (possibly infinity), and \(L(Y)=\sum_{r=1}^{p-1}Y^r/r\) over \(\mathbb F_p\). For an integer threshold \(B\), put
\[
 C_a(t,B)=\#\{0\le k<a:B+2k<t\}
          =\min(a,\max(0,\lfloor(t+1-B)/2\rfloor)).
\]
For \(t=\infty\) use \(C_a=a\). For \(\xi\ne1\), let \(w(\xi)=0\) if \(L(\bar\xi)=0\) and \(\bar\xi\notin\mathbb F_p\), and \(w(\xi)=1\) otherwise. Then, with brackets denoting squareclasses,
\[
 [\operatorname{disc} F_n]_p
  =[(-1)^{n(n-1)/2}n\operatorname{Res}(G_N,A)]_p[p]^E,
 \quad
 E=C_a(t_1,h+1)+\sum_{\xi\ne1}w(\xi)C_a(t_\xi,h+2),
 \qquad G_N=(X^N-1)/(X-1).
\]
The formula assumes the tame resultant is nonzero; if it vanishes, so does the discriminant, by the same resultant identity. The sum is over roots, not residue orbits counted once. In particular, for odd square \(n\) the prefactor sign and \(n\) disappear. At \(p=3\), \(L(Y)=Y-Y^2\) has no nonidentity root, so all \(w(\xi)=1\). Wild factors introduce no nonsquare angular unit for any odd \(p\).

## Weighted reciprocal lemma

Let \(s\ge0\), \(c\ge1\), \(r\) a \(p\)-unit integer, and \(M=Np^s\). For a nonidentity tame \(z\) with \(z^N=1\), in the unramified valuation ring:
\[
 \sum_{i=0}^{M-1}\frac1{r+p^ci}\equiv \frac{Np^s}{r}\pmod {p^{s+1}},\qquad
 \sum_{i=0}^{M-1}\frac{z^i}{r+p^ci}
  \equiv\frac{Np^{s+c}}{r^2(1-z)}\pmod {p^{s+c+1}}.
\]
To see the precisions, expand the reciprocal in its convergent geometric series. A power sum up to \(J-1\), for \(J=Np^s\) or \(p^s\), satisfies \(v_p(\sum_{i<J} i^m)\ge s-\lfloor\log_p(m+1)\rfloor\): expand into integral multiples of \(\binom{i}{j}\) and use \(\sum_{i<J}\binom{i}{j}=\binom{J}{j+1}=\frac{J}{j+1}\binom{J-1}{j}\). We use \(0^0=1\) for the constant term. This gives the first formula because \(cm-\lfloor\log_p(m+1)\rfloor\ge1\) for \(m\ge1\). For the second, write \(i=u+Nv\) with \(0\le u<N\); the coefficient of \(v^m\) cancels in \(\sum_u z^u(u+Nv)^m\). Thus weighted sums for \(m\ge1\) have valuation \(\ge s-\lfloor\log_p m\rfloor\). All \(m\ge2\) terms vanish at the stated precision since \(cm-\lfloor\log_p m\rfloor\ge c+1\). The constant term is zero and the linear term uses the exact geometric identity \(\sum_{i<M}i z^i=-Np^s/(1-z)\).

## First fractional term at each wild conductor

Fix \(1\le b\le a\), a primitive \(p^b\)-th root \(\zeta\), \(s=a-b\), and \(\lambda=\zeta^{p^{b-1}}-1\). Terms with denominator valuation \(j\ge b\) vanish in \(A(\xi\zeta)-A(\xi)\). For \(j<b\), put \(c=b-j\), and group \(k=p^j(r+p^ci)\) for \(1\le r<p^c\), \(p\nmid r\), \(0\le i<Np^s\). The wild difference is constant in a group, and the tame weight is \(\xi^{p^jr}z^i\) with \(z=\xi^{p^b}\). For \(j<b-1\), the integer part from the reciprocal lemma is at least one larger than the top-shell integer part in the identity case and at least two larger in the mixed case. The extra wild factor always has positive valuation. Therefore these shells are strictly above the leading term exhibited next.

* **Identity.** The \(j=b-1\) shell has integer scale \(p^{h+2s+1}\) and residual linear coefficient \(N\sum_{r=1}^{p-1}r/r=-N\ne0\) for \(\lambda\). Thus the difference has valuation exactly \(h+2s+1+1/(p-1)\).
* **Mixed.** The \(j=b-1\) shell has integer scale \(p^{h+2s+2}\) and constant unit \(N/(1-z)\). At this scale its residual polynomial in \(\lambda\) is
  \[
    T_y(\lambda)=\sum_{r=1}^{p-1}\frac{y^r}{r^2}((1+\lambda)^r-1),\qquad y=\overline{\xi^{p^{b-1}}}.
  \]
  The first coefficient is \(L(y)\). If it vanishes, the second is \(\sum y^r/2\), nonzero precisely when \(y\notin\mathbb F_p\), as \(\sum y^r=(y^p-y)/(y-1)\). If both vanish, \(y\in\mathbb F_p^\times-\{1\}\) and \(p\ge5\) (for \(p=3\) the first coefficient never vanishes there). The third coefficient is \((\sum r y^r)/6=-y/(6(y-1))\ne0\), by differentiating that same geometric polynomial before evaluating. Thus the exact fractional order is \(\ell/(p-1)\), where \(\ell=1,2,3\) in these three cases. It is always strictly between zero and one. Those cases are independent of \(b\) because \(y\) is a Frobenius power of \(\bar\xi\).

The error from the reciprocal congruences has at least one additional integer digit, so it cannot cancel the leading fractional term. This checks the otherwise delicate finite-log-zero case: a nonsplit zero makes the mixed norm square, whereas a split zero increases the first fractional index from one to three but still gives the same odd norm class.

For a tame base of residue degree \(f\), the wild extension is totally ramified of degree \(\varphi(p^b)\). If the integer tame depth \(t_\xi\) is at most the integer part of the fractional difference, the tame value dominates; its norm is a square times a principal unit. If \(t_\xi\) is larger, the leading expression is \(p^m\lambda^\ell\) times a unit. The norm of the unit has residue its leading residue to the even power \(\varphi(p^b)\) and hence is square; the scale contributes even valuation; and \(N(\lambda)=p^{p^{b-1}}\). The wild class over the tame base is \([p]^\ell\). Norming to \(\mathbb Q_p\) multiplies the valuation bit by \(f\), precisely the root-count convention above. Multiply over all primitive tame and wild factors, using \(F'_n=G_n\) and \(\operatorname{disc}F_n=(-1)^{n(n-1)/2} n\operatorname{Res}(G_n,F_n)\). Replacing \(F_n\) by \(A\) adds only a square scale since \(n-1\) is even.

## Consequence: eventual period four for every fixed odd cofactor

For fixed \(N,p\), relabel the tame roots by \(z=\xi^{p^a}\) and put
\[
 B_\infty(z)=\sum_{r\ge0}p^{h+r}
       \sum_{\substack{1\le u\le Np^r\\p\nmid u}}\frac{z^{u p^{-r}}}{u},
\]
where the inverse exponent is modulo \(N\). For \(r\ge1\), the inner sum has valuation at least \(r\). At nonidentity \(z\) group by \(u\bmod p^r\) and cancel a geometric sum of length \(N\); at the identity sum units in blocks of length \(p^r\) using opposite residues. Thus \(A(\xi)=B_\infty(z)+p^{h+a}+O(p^{h+2a+2})\). When \(B_\infty(z)\ne0\), depth and angular unit stabilize at large \(a\), and the cap at a eventually does not bind. When \(B_\infty(z)=0\), the exact depth is \(h+a\) with normalized residue 1, so the identity count is \(\lfloor a/2\rfloor\) and nonidentity count \(\lfloor(a-1)/2\rfloor\). Adding four to \(a\) preserves both parities; it also preserves the tame class from the depth \(h+a\) and the prefactor. The Frobenius-invariant finite-log weight is unaffected by relabeling. Thus the full \(p\)-adic class for an odd tower with fixed \(N,p\) is eventually periodic in \(a\) with period dividing four (when the class is defined; all sufficiently large \(a\) have nonzero tame values by this argument). No nonvanishing hypothesis on the limiting values is needed. For odd square \(N\) and even \(a\), a nontrivial periodic class gives an infinite strict-Q3 subsequence by irrationality of \(\log_2p\) and density of irrational rotations. More precisely, adding two to a preserves the tame class and multiplies the eventual wild class by [p] to the parity of the weighted count of zero limits (count the identity with weight 1, and each nonidentity root with weight w). If this count is odd, at least one of the two even-exponent classes is nonsquare, without a computation of any of the nonzero limiting values. The formula does not show a nontrivial class for each tower and does not replace unramified prime selection when all ramified classes vanish, as in [#483](https://github.com/porarrirr/yamamura-conjecture/pull/483).

## Verification scope

The supporting Lean file proves the actual residue polynomial has order 1, 2 or 3 over a general residue field, the ternary degree-one case, the exact interval count, and the period-four/two-step parity arithmetic. The weighted reciprocal p-adic estimate, its identification with the residue polynomial in the cyclotomic field, and the local norm comparison are written proofs, not Lean theorems. The Python replay directly folds the original summands in the tame and wild cyclotomic quotients, independently checking their fractional leading orders, including \(p=11\) at a nonsplit order-3 finite-log zero and \(p=59\) at the split order-29 finite-log zero with residue \(4\).

## Lean verification status

`Yamamura.Research.WildDepthStaircase` compiles under Lean 4.36 and is kernel-checked: active level thresholds and counts, period-four and two-step toggle arithmetic for the finite-log zero staircase, and the residual polynomial trailing-degree wild coefficients in odd characteristic — the first #131 residue-field obligation. Registered as graph node `wild-depth-staircase-input`. The reciprocal p-adic precision lemma, cyclotomic identification, and norm/discriminant bridge remain written proofs.
