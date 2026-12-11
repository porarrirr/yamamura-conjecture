# Long/short numerator overlap for clipped harmonic bands

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [scope and pivot](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7604454766), [#554](https://github.com/porarrirr/yamamura-conjecture/pull/554), [#619](https://github.com/porarrirr/yamamura-conjecture/pull/619), [#620](https://github.com/porarrirr/yamamura-conjecture/pull/620), and [#621](https://github.com/porarrirr/yamamura-conjecture/pull/621). Mathematical research, target/exploration. No route, fixed target, result, graph, toolchain, workflows, or verifier changes.

## Result and boundary

Write \(b=tq+r\), \(0\le r<t\), \(1\le q<t\), and \(p>b\) prime. A clipped harmonic row at \(i\) acts on coordinates \(w_0,\ldots,w_q\) by
\[
 \sum_{j=0}^{q-1}\frac{w_j}{i+tj}
  +[i\le r]\frac{w_q}{i+tq},\qquad 1\le i\le t.
\]
The indicated summand is absent on a short row. Let \(O=2q-t\) and \(d=q-r\). For each odd \(O=7,9,\ldots,21\) and every \(1\le d\le O-2\), these rows have **no geometric solution** \(w_j=y^j\) over any field of characteristic \(p\). For \(q\ge O+2\) the certificate is stronger: there is no nonzero kernel at all. For the first feasible \(q=O+1\), a kernel may exist, so the geometric assertion is checked separately. This is unbounded in \(q,t,p\) for each of the 96 shapes.

Combining with #619–#621 gives a necessary digit bound for an actual root \(x\) of \(H_b(X)=\sum_{j=1}^b X^j/j\) with \(x^t\in K,\ [K(x):K]=t\) for odd \(t\ge3\):
\[
                  2b\ \ge\ t^2+24t-19.
\]
If \(x\ne0\) and has this relative degree then \(x,\ldots,x^t\) form a basis and expansion of \(H_b(x)\) gives \(w_j=(x^t)^j\). The conclusion controls **support of a leading harmonic band** only. It gives neither a nonsquare unit nor a surviving odd full-discriminant valuation.

## 1. The overlap identity, with no geometric assumption

Put \(K_0=tq\), \(D(X)=\prod_{j=0}^{q-1}(X+tj)\), \(P(X)=\prod_{i=1}^r(X-i)\), \(S(X)=\prod_{i=r+1}^t(X-i)\), and \(B(X)=(X+K_0)S(X)\). The long and short rational sums satisfy
\[
  R_{\rm long}(X)-R_{\rm short}(X)=w_q/(X+K_0).
\]
After multiplication by their two respective denominators \(D(X)(X+K_0)\) and \(D(X)\), their numerators must be \(P U\) and \(S V\): the corresponding consecutive rows give distinct zeros. Thus
\[
 P U - B V = w_q D,\qquad \deg U\le d=q-r,\qquad
 \deg V\le h=q-1-(t-r)=O-1-d.                       \tag{1}
\]
The coefficient columns are the coefficients of \(X^j P\), \(X^k B\), and \(D\), for \(0\le j\le d,\ 0\le k\le h\); signs can be absorbed in the unknown vector. There are \(N=O+2\) columns. A nonzero kernel of clipped rows gives a nonzero coefficient vector: if \(w_q=0\), the shared numerator of degree at most \(q-1<t\) vanishes at all \(t\) rows, so it is zero, and evaluating at each pole recovers every remaining residue as zero. Hence all maximal minors of coefficient matrix (1) must vanish in any bad characteristic.

This differs from the single-numerator geometric shift of #619–#621. In particular it permits both cofactors and a vanishing leading coefficient. At the first quotient \(q=O+1\) there are only \(N=q+1\) coefficient rows, so there is no excess row and some primes can really give rank defect. At \(q=O+2\), the next coefficient row beyond \(q\) can still be included as zero.

## 2. Exact certificates without factoring large integers

For each fixed shape the top coefficient at index \(i\) of \(P\) and \(B\) has degree in \(q\) at most \(2i\). One proof is that power sums over a consecutive interval with linear endpoints are polynomials of degree at most \(j+1\) for the \(j\)-th power, and the elementary symmetric coefficients satisfy Newton identities; the additional factor \((X+tq)\) contributes one degree-two term. For \(D\), its coefficient at index \(i\) has degree at most \(3i\), because the elementary symmetric coefficient of \(0,\ldots,q-1\) is multiplied by \(t^i\) with \(t=2q-O\). An index below zero means zero. If \(I\) is a set of coefficient indices and \(k=\max I\), this bounds the whole determinant degree by
\[
  2\sum_{i\in I} i-d(d+1)-h(h+1)+k.
\]
These polynomials are determined by forward differences from integer samples, with the indicated degree factorial clearing their denominators. Only minors using the first \(N\) coefficient rows or one replacement from the next two are needed. One exact rational linear solve gives all one-row replacements at an integer sample (by the multilinearity of the determinant), with direct determinant fallback if the first square matrix is singular. The checker independently compares each resulting polynomial to direct determinants at two more values of \(q\), including one beyond the interpolation segment.

On \(q\ge q_{\min}=O+2\), all scalar contents stripped from the determinant polynomials have prime factors at most the minimal digit \(b_{\min}\) for this shape. The common primitive polynomial factor also divides a product of powers of \(q-a\) with \(0\le a\le O+1\), checked by exact division. These are units for \(p>b\ge b_{\min}\) since \(O+2\le q<p\). Therefore a bad prime must divide the nonzero gcd of the resultants of a fixed normalized determinant with all other selected normalized determinants, and must give a common zero of the normalized family.

We strip only primes at most \(b_{\min}\) from that positive integer. We do **not** need to factor the remaining integer \(N_0\). The replay runs Euclid modulo \(N_0\), using monic divisors only after testing their leading coefficients for invertibility. On encountering a nonunit with gcd \(s\), it splits into moduli \(s,N_0/s\) and restarts. They need not be coprime; every prime divisor is still covered, and the process descends. On each leaf all operations specialize to the Euclidean computation in each residue field. The resulting monic gcd is constant or divides, in the leaf ring, a checked power of \(\prod_{a=1}^{O+1}(q-a)\). Thus modulo every possible \(p>b\), its roots are excluded by \(O+2\le q<p\). This establishes the pointwise support exclusion without a prime sampling claim or a heuristic large integer factorization.

For \(q=O+1\) the rectangular determinant argument is not used. The gcd of resultants of the first **geometric row polynomial** with the other cleared row polynomials has no prime factor greater than \(b\) in every one of these 96 cases. All denominator clearings use factors at most \(b\), so this is exhaustive in \(p\).

## 3. Digit corollary and small high quotients

Too many short rows exclude \(r\le t-q\), and too many long rows exclude \(r\ge q+1\), by the respective numerator degrees. The two remaining edges \(r=q\) and \(r=t-q+1\) are excluded by #619 and #620. Thus \(t-q+2\le r<q\). For odd \(t\) this means \(2q-t\ge3\) odd. #621 excludes \(O=3,5\), and the overlap certificate excludes odd \(O=7,\ldots,21\); hence \(2q\ge t+23\). Now
\[
  2b\ge(t-1)2q+2t+4\ge t^2+24t-19.
\]
In the high-quotient sector \(q\ge t\), the short numerator excludes the exact endpoint \(b=t^2\); \(b\ge t^2+1\) already suffices if \(t\ge24\). For odd \(3\le t\le23\), the exact row-resultant replay covers the 451 smaller high-quotient digits. The only nontrivial prime support is \(t=3,b=10,p=11\), already found in #620: the common row gcd is \(Y-1\), so \(x^3=1\) cannot have degree 3 over its base. Finally \(b<t\) is impossible by relative degree.

## 4. Independent rank criterion, spacing, and falsification

Let \(K_0=tq\) and \(S=S_r\) as in (1). If \(1\le r<t\) and \(h\ge0\), rank defect is equivalent to the existence of a polynomial of degree at most \(h\) interpolating
\[
                  f_r(i)=D(i)/[(i+K_0) S_r(i)],\qquad 1\le i\le r.
\]
In one direction normalize \(w_q=-1\) in (1). In the other, take short numerator \(S_r V\); the rational partial-fraction residues recover \(w_0,\ldots,w_{q-1}\), and \(w_q=-1\) makes the first \(r\) equations hold. The distinct poles have unit differences because \(p>b\). The global sign \( (-1)^{t-r}\) from the denominator may be ignored.

**Single-sequence prefix-moment reformulation.** Let \(T=PS_r=\prod_{i=1}^{t}(X-i)\) and
\[
 \rho_i=\frac{D(i)}{(i+K_0)T'(i)}.
\]
For a prefix \(r\), only indices \(i\le r\) are used, so these denominators are units. The rank defect condition is exactly
\[
               \sum_{i=1}^{r}i^a \rho_i=0\quad(0\le a<t-q).       \tag{2}
\]
Indeed \(T'(i)=P'(i)S_r(i)\) at \(i\le r\), and the left side is the leading, degree-\((r-1)\) coefficient of the interpolant to \(i^af_r(i)\) on those \(r\) points. If the degree is \(\le h\), this coefficient vanishes for all indicated \(a\). Conversely if the interpolant to \(f_r\) has degree \(s>h\), set \(a=r-1-s\); this is one indicated index, and the leading coefficient of \(X^a\) times that interpolant is nonzero. Thus the two rational numerator lengths give a fixed collection of moments of one prefix weight sequence, rather than a separate polynomial at every remainder.

**Spacing theorem.** For fixed \(t,q,p\), suppose two clipped remainders \(r<r'\) have \(p>tq+r'\) and both are rank-defective. Then \(r'-r>t-q\). Otherwise multiply the interpolation polynomial at \(r\) by \(L(X)=\prod_{j=r+1}^{r'}(X-j)\); this polynomial agrees with the one at \(r'\) at the first \(r\) points because \(S_r=L S_{r'}\). Both have degree at most \(h'=q-1-t+r'<r\), so they are equal. At \(r+1\) the product vanishes but \(D(r+1)/[((r+1)+K_0)S_{r'}(r+1)]\) is nonzero. All factors used are units since \(p>tq+r'\). Equivalently, subtract (2) for the two prefixes: if their gap is at most \(t-q\), the resulting interval has a full Vandermonde moment block, forcing all of its nonzero \(\rho_i\) to vanish. This theorem applies at arbitrary offsets and does not assert that two separated defects can occur.

**Independent finite check.** Forward differences in characteristic \(p>b\) detect exactly whether the interpolation degree is at most \(h\), as \(j!\) is then a unit. An exact scan of 142,190 cases through \(t=122\), both parities, for \(q\le t-2\) and \(\max(1,t-q+1)\le r\le q\), leaves no rank defect at any \(p>b\). The checker clears the \(r\) denominators, takes the gcd of the integer forward differences of orders \(h+1,\ldots,r-1\), and strips only factors at most \(b\). A second, separately replayable test of (2) for the hardest \(q=t-2\) slice checks 123,256 remainders through \(t=500\) (both parities). It uses only the two prefix moments, clearing denominators anew on the prefix rather than introducing primes from later rows. It also finds no rank defect. These ledgers suggest a stronger theorem with at least one row beyond square \(t\ge q+2\), but do not prove it for arbitrary \(t\).

**Actual counterexample at a square matrix.** For \(t=9,q=8,r=3,b=75,p=131\) the matrix has rank 8, with kernel generated by \((60,119,107,6,116,31,2,62,1)\). The first three coordinates fail geometricity. This occurs at the strict-Q3 odd square \(n=3824042917977^2\), \(K=83\), leading base-131 depth 11. The orders modulo 9 and 81 are 6 and 54 so the primitive conductor-81 relative length over its ninth-power base is exactly 9. This is a counterexample to a rank-only argument at the first feasible quotient, not to the harmonic or discriminant statement.

**Independent actual positive controls.** Each of the 96 shapes occurs at an odd strict-Q3 square with a primitive conductor \(127^2\) and split base at a prime \(p\equiv1\bmod127,\ p\not\equiv1\bmod127^2\). The degree and leading digit are checked exactly. The first row is independently coprime to \(\Phi_{127}\) over the corresponding prime field; these are controls, not a replacement for the unbounded certificate.

## Reproduction

Run \(\texttt{python3 Yamamura/Research/check_overlap_harmonic_lanes.py}\) with Python 3.12.16 and python-flint 0.9.0. For the separate direct rank ledgers pass \(\texttt{--rank-scan 122}\) (77.85 s, 21,620 KiB) and \(\texttt{--two-moment-scan 500}\) (42.25 s, 22,964 KiB). Lean checks the kernel/minor implication, the Euclidean common-root and composite support steps, interpolation incompatibility, the digit inequalities, and integer control geometry. The determinant degree identities, coefficient-to-norm transfer and exact-arithmetic certificates are written arguments and external checks, not a full Lean formalization. Run \(\texttt{lake exe cache get}\), \(\texttt{python3 -m unittest discover -s tests}\), and \(\texttt{python3 scripts/verify.py}\).

**First residual goal:** prove or refute the rank-only conjecture with one or more rows beyond square without fixing the offset. The proof must cope with moduli greater than the digit, not just characteristic zero. Large leading digits, fully split primes, and a surviving nonsquare witness for every degree still remain open.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.HarmonicNumeratorOverlap` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of `Yamamura.Research.HarmonicNumeratorOverlap` and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.HarmonicNumeratorOverlap` compiles under Lean 4.36 and is kernel-checked: the kernel-to-minor overlap implication, common-root preservation, prime support splitting, interpolation incompatibility, and the digit bound `2b≥t²+24t−19` arithmetic behind the 96 interior band exclusions. Registered as graph node `harmonic-numerator-overlap-input`. The numerator derivation, resultant certificates, and rank ledgers remain unformalized.
