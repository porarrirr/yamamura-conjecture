# Positive upper characters can force additional surviving primes

Refs #1 (target/exploration), [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7586191928), #315, #472, #535, #565, #569 and #571. Plain positivity of an upper signed cut does **not** show that its sector is empty: an observed odd row in that cut forces a *second* odd row.

This gives actual upper witnesses at three strict-Q3 odd squares. The degrees may already be known nonsquare by other methods; the result here is upper witness multiplicity and, at \(21^2\), a high cutoff:

| Degree \(n\) | Upper axis signs | Certified surviving witnesses strictly above the degree |
|---:|:---|:---|
| \(21^2=441\) | 3: positive; 7: negative | \(491\), another prime **above \(10^9\)** in the 3-inert sector, a third in the disjoint 7-inert sector, and \(883\) outside both sectors (#472) |
| \(225^2=50{,}625\) | 3: positive; 5: negative | \(265511\), another prime in the 3-inert sector, and a third in the disjoint 5-inert sector |
| \(675^2=455{,}625\) | **both positive** (3 and 5) | \(6423523\) and another prime in the same 5-inert sector |

As with the \(2629^2\) case of #565, these computations refute the auxiliary assertion that some upper axis must be negative. The new point at \(675^2\) is that the positive axis ledger and the one measured row suffice to infer the *second* above-degree prime; it is not inferred from a small-prime witness or from a squareclass sign of only one factor.

## Exact upper sign and the two-sector argument

For an odd square \(n\), put \(L=\operatorname{lcm}(1,\ldots,n)\), \(A=LF_n\), and \(R_d=\operatorname{Res}(\Phi_d,A)\). Write \(D_n=\operatorname{disc}(F_n)\). The exact identity
\[
 D_n=n L^{1-n}\prod_{1<d\mid n}R_d
\]
has a square prefactor. The relevant \(R_d\) are positive by complex conjugate pairing of the evaluations. Let \(n\) have exactly two distinct prime factors \(q,r\), and retain the block \(T_q=\prod_{1<d\mid n,\ q\nmid d}R_d\). Write \(m\) for the prime-to-\(q\) part of \(n\); this block is the resultant with \(S_m=1+X+\cdots+X^{m-1}\).

For \(p\ne q\) with \((p/q)=-1\), the residue degree of a primitive \(q\)-th root at \(p\) is even. Every discarded conductor contains \(q\), and this remains so in its prime-to-\(p\) part even if \(p\mid n\). The norm valuation at \(p\) of each discarded factor is a multiple of this even residue degree. Thus
\[
 v_p(D_n)\equiv v_p(T_q)\pmod2
 \qquad\text{if }(p/q)=-1.
\]
For \(p>n\) inert on **both** axes, each nonidentity conductor sees at least one of the two even residue degrees, and \(v_p(D_n)\) is even. The two nonzero odd-witness sectors are therefore disjoint, even though the sets of inert primes themselves intersect.

Assume \(q\nmid T_q\), as verified at the examples. Let \(B\ge n\), and \(U_q(B)\) be the part of \(T_q\) on primes \(p>B\). Then
\[
 (U_q(B)/q)
   =(T_q/q)\prod_{\substack{p\le B\\(p/q)=-1}}
           (-1)^{v_p(T_q)}.
\]
This gives the parity of the number of **distinct** primes \(p>B\) in that sector with \(v_p(D_n)\) odd. Hence a negative sign forces a first one, and a positive sign plus one observed such prime forces a second. More generally remove any checked set of odd rows from this parity; the unobserved rows have its complementary parity. This produces new witnesses without locating them, or identifying an odd exponent in any omitted factor.

## Complete lower ledger, including wild retained roots

For \(p\le n\) let \(E=\lfloor\log_p n\rfloor,\ b=\lfloor n/p^E\rfloor\). Put \(A_p=p^E F_n\). Modulo \(p\), \(A_p=H_b(X)^{p^E}\), with \(H_b(X)=\sum_{i=1}^bX^i/i\). Relative to \(A\), replacing \(A_p\) changes each norm only by a \(p\)-unit, with exponent even. At the cut prime \(q\) the raw sign is thus that of the reversed resultant of the monic \(K_b=bH_b/X\) and \(S_m\bmod K_b\), with no extra sign (the degree \(m-1\) is even). The leading-digit-one case is a monomial and gives +1 directly. The raw signs in the table are all +1, including the base-3 leading-2 cases and the base-5 leading-3 case at \(225^2\).

For the lower ledger, \(p=2\) and \(n/2<p\le n\) have \(b=1\), so there are no supporting roots. At an unramified \(p\) in the nonresidue sector, a retained prime-power conductor has odd residue degree exactly when the order modulo \(r\) is odd (lifting can multiply it only by the odd \(r\)). Otherwise it can be discarded from the sign calculation. For every remaining prime the support is exactly the gcd of \(H_b/X\) with \(S_m\). A power-mod gcd (remove the identity from \(X^m-1\)) and a separate direct coefficient fold agree at **every** retained prime. For the supported rows, evaluate the resultant modulo increasing \(p^k\) from an \(X^m-1\) fold of \(A_p\); any nonzero residue gives the exact valuation. This method works without assuming a simple or split residual root.

At \(p=r\) the supporting-root test is \(H_b(1)\ne0\), since the retained roots collapse to 1. When it vanishes, use a ramified integral basis rather than treating the coincident residues as separate linear roots. For \(d=r^j\), reduce \(A_r\) first by the monic \(\Phi_d\), then translate the remainder to \(\pi=\zeta_d-1\). As \(\Phi_d(X+1)\) is Eisenstein, \(\operatorname{ord}_\pi(r)=\varphi(d)\) and the residue degree is one. The valuation of the factor norm is
\[
 v_r(R_d)=\min_i\{i+\varphi(d)v_r(a_i)\}
 \quad\text{for }\ A_r(\zeta_d)=\sum_{i<\varphi(d)}a_i\pi^i.
\]
There is no cancellation at the minimum: these coordinates are distinct modulo \(\varphi(d)\). Once a coefficient is nonzero modulo \(r^k\), the minimum is \(<k\varphi(d)\) and undetermined coefficients cannot affect it. This avoids building a cyclotomic resultant to precision \(r^{1457}\) for the largest wild row. The table also agrees with the scalar pure-valuation formula of #569 (the scalar \(A_3(1)\) has depth 2 for both displayed degrees).

| \(s\) | cut \(q\) | \(m\) | all supporting lower \(p:v_p(T_q)\) after even-degree filtering | upper sign |
|---:|---:|---:|:---|:---|
| 21 | 3 | 49 | none | + |
| 21 | 7 | 9 | 103:1 | − |
| 225 | 3 | 625 | 11:2, 41:1, 101:1 | + |
| 225 | 5 | 81 | 3:160, 103:1 | − |
| 675 | 3 | 625 | 11:2 | + |
| 675 | 5 | 729 | 3:1456, 163:1, 119557:1 | + |

The individual wild depths at \(n=225^2\) are \((4,12,36,108)\); at \(675^2\) they are \((4,12,36,108,324,972)\). The scalar formula and exhaustive lower checks exclude an untreated ramified sign flip. One must also distinguish an active residual row from an **odd** row: the unramified 11-rows have valuation two, not one.

## Exact upper rows and the one-billion bound

Each named upper prime has a single linear residual root in the **entire** retained \(S_m\) block. Its Teichmüller lift gives nonzero \(F_n(x)\bmod p^2\) of depth one, both by direct Horner evaluation and by the normalized block resultant. This verifies odd valuation in \(D_n\) after all retained and omitted conductors, not just in the small factor that initially found the candidate.

| \(s\) | cut | \(p\) | root order | residual \(y\) |
|---:|---:|---:|---:|---:|
| 21 | 3 | 491 | 49 | 176 |
| 225 | 3 | 265511 | 5 | 262174 |
| 675 | 5 | 6423523 | 3 | 5070110 |

The normalized values at the lifts, in table order, are \(14239\), \(1525891717\), and \(15628688399920\) modulo \(p^2\). Each is a nonzero multiple of its prime.

For \(n=441\) only, compute the actual integer \(T_3=R_7R_{49}\) by folding the integral harmonic polynomial \(A\) into 49 coordinates. The single geometric resultant and product of the two individual cyclotomic resultants agree, at 30,478 bits. All eligible odd primes \(441<p\le10^9\) are in classes \(11,23,29\bmod42\), because they are inert at 3 and have odd degree at the 7-adic conductor. A complete segmented sieve visits **12,712,390** eligible primes. Batch integer gcds on the exact norm find only 491, with valuation one. Since \((U_3(441)/3)=+1\), removing this sole odd row through \(10^9\) forces an additional odd prime **strictly larger than \(10^9\)** with \(p\equiv2\bmod3\) and \((p/7)=+1\). The upper 7-inert witness remains a third distinct prime. The previously known \(883\) from #472 has \(883\equiv1\bmod3,7\) and is therefore distinct from all three; an independent full-block resultant modulo \(883^2\) is \(665782=754\cdot883\). The bound comes from an exact full retained norm, not from pruning to a single conductor or an estimate for expected prime density.

## Verification and remaining gap

```sh
python3 -m pip install python-flint==0.9.0
python3 Yamamura/Research/check_positive_upper_character.py
# Faster replay of all lower and named-witness assertions, without the large cutoff:
python3 Yamamura/Research/check_positive_upper_character.py --cutoff 0
lake exe cache get
lake env lean Yamamura/Research/PositiveUpperCharacter.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Lean verifies the parity ledger, disjoint companion extraction, and the Eisenstein coordinate arithmetic. The number-field linkage, root calculations, and full integer sieve are separate proof and exact external certificates. The first remaining obligation for a pointwise approach is to force a seed odd row or a negative sign *uniformly*, including fully split upper sectors, or to find an independent global noncancellation argument. A joint positive sign is now an exact counterexample to a negative-sign-only selector, not a counterexample to Yamamura.

Recorded runs: Python 3.12.16 / python-flint 0.9.0, 40.68 seconds including startup and the billion cutoff, 36,492 KiB peak RSS; the p=883 full-resultant control was also replayed separately. Lean/Mathlib 4.36.0: targeted cache, 8 tests, 4,198 build jobs, both kernel replays and the verifier audit passed. The research module has 5 direct and 2,837 transitive imports. The fixed target was not changed and remains open.

## Lean verification status

`Yamamura.Research.PositiveUpperCharacter` compiles under Lean 4.36 and is kernel-checked: the character ledger, companion count forcing a second surviving odd prime in a positive sector, disjoint-sector separation, and the ramification-coordinate calculation. Registered as graph node `positive-upper-character-input`. The cyclotomic assembly and the large numeric scans remain unformalized.
