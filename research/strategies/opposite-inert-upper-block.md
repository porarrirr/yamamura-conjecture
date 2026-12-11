# Full above-degree witnesses at 5103² and 7203² by two inert-axis cuts

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7584572356)), #315, #532, #537, #539, #550, #559 and #565. The signed-conductor mechanism and small-prime local norm reduction are prior. The new certificate uses the **other** inert axis and audits complete tame blocks, not isolated factors. It does not rely on any of the large 3-power gcd replays.

## From the whole 3-symbol to a surviving upper prime

Put \(n=5103^2=26{,}040{,}609=49\cdot3^{12}\), \(L_n=\operatorname{lcm}(1,\ldots,n)\), and
\[
 R_d=\operatorname{Res}(\Phi_d,L_n F_n),\qquad T=R_7R_{49}.
\]
The norm products are positive by complex conjugate pairing. The exact rational discriminant is \(n L_n^{1-n}\prod_{1<d\mid n} R_d\), since \(n\equiv1\pmod4\). The prefactor has even valuation at every prime.

For any prime \(p\equiv2\pmod3\), every 3-containing conductor of \(n\) contributes even valuation: its prime-to-\(p\) part still contains 3, so the residue degree is even. This includes the relevant norm divisibility by residue degree, not a claim that each of these factors is a unit. Consequently an odd valuation in \(T\) in this sector is an odd valuation in the full discriminant. Also if \((p/7)=-1\), both 7-power conductors have even valuation, so a witness in the opposite axis must have \((p/7)=+1\).

The leading base-3 digit is 1 (\(e_3=15\)); modulo 3 the normalized polynomial is the monomial \(X^{3^{15}}\). The product of the nonidentity 49th roots is 1, and the change from normalization to \(L_n F_n\) is by a unit whose exponent is even. Therefore \(3\nmid T\) and \(T\equiv1\pmod3\).

Let \(U\) be the part of \(T\) supported on primes larger than \(n\). The complete below-degree audit below shows that the **only** contributing prime \(p\equiv2\pmod3\) is \(11789\), with \(v_{11789}(T)=1\); primes forced even may divide \(T\) but do not affect the sign. Thus \(U\equiv2\pmod3\). It follows that
\[
 \boxed{\exists p>26{,}040{,}609:\quad
 p\equiv2\pmod3,\quad(p/7)=+1,\quad
 v_p(\operatorname{disc}(F_{5103^2}))\text{ odd}.}
\]
This proves actual survival in the full discriminant without locating the upper prime. It is **disjoint from the** \(p\equiv1\pmod3,(p/7)=-1\) **sector** of #537/#559; it neither establishes the four-/24-billion bounds for this new witness nor says that a particular prime of their pinned \(R_3\) cofactor survives. It is not first nonsquare coverage of the degree. Although the 3-adic rational discriminant is locally square, the 3-symbol on the upper *part* of the tame block is negative.

## Exact complete audit, without a giant norm

For \(p\le n\), put \(E=\lfloor\log_p n\rfloor\), \(b=\lfloor n/p^E\rfloor\). The reduction of \(p^E F_n\) is \(H_b(X)^{p^E}\), with \(H_b=\sum_{i=1}^b X^i/i\). All primes \(p>n/2\) and the prime 2 have \(b=1\), thus no support. A prime \(p\ne3,7\) with \(p\equiv2\pmod3\) and \((p/7)=-1\) contributes even valuation by the residue-degree argument; 7 is a positive residue mod 3 and does not affect the upper sign. The remaining supporting residual points are exactly the roots of
\[
 \gcd(K_b,S_{49}),\qquad K_b=H_b/X,\quad S_{49}=1+X+\cdots+X^{48}.
\]
The Frobenius power in the normalized reduction does not change the zero set or the support condition. This uses separability of \(X^{49}-1\) for \(p\ne7\), including if \(K_b\) has repeated roots.

The sieve through \(n/2\) visits all 425,409 nonresidue primes in the indicated prefiltered class (excluding 2, 3, 7); 212,710 remain after the even-degree sieve. An \(X^{49}-1\) power-mod/gcd calculation and an independent direct coefficient-fold/gcd with \(S_{49}\) agree at **every retained prime**: exactly \(p=11789\), \(E=1\), \(b=2208\), with residual polynomial \(X+9960\). The sole root is \(y=1829\) of exact order 7, not 49. The Teichmüller lift modulo \(p^2\) is \(x=83845197\). The exact normalized value is
\[
 pF_n(x)\equiv14{,}441{,}525=1225p\not\equiv0\pmod{p^2}.
\]
There is one valuation-one factor in the tame block at this prime; every other point is a unit. In particular \(p=11789\) is also a distinct **below-degree** odd witness in the full discriminant (without a claim that its full rational valuation is exactly one).

The lift check avoids summing \(n\) terms at each prime. For a target precision \(p^k\), retain only the denominators \(i=p^v j\) with \(p\nmid j\) and \(e-v<k\); set \(h=p^{k-e+v}\), \(x_0=x^{p^v}\), and write \(\lfloor n/p^v\rfloor=a h+r\). Inversion modulo \(h\) is periodic, so the layer is the complete inverse word at \(x_0\), times \(1+x_0^h+\cdots+x_0^{(a-1)h}\), plus the incomplete tail shifted by \(x_0^{a h}\), all multiplied by \(p^{e-v}\). In the scalar implementation the geometric denominator is a unit because the lifted root has nontrivial order prime to \(p\). The independent fold works in \((\mathbb Z/p^k)[X]/(X^{49}-1)\): it counts complete shift cycles and a cyclic sliding window, and evaluates only at the end. Both reproduce the exact value.

## A second actual upper witness, at 7203² on the other axis

For \(n=7203^2=51{,}883{,}209=9\cdot 7^8\), interchange the roles of 3 and 7: retain \(T=R_3R_9\) and use the nonresidue sector modulo 7. Every 7-containing conductor has even valuation at such primes. The leading 7 digit is again 1 (\(e_7=9\)), so the unstripped 7-character of the retained block is positive. The only ramified prime relevant to the sign stripping is 3; its leading digit is 1, so both retained factors are units there.

Among all 810,830 primes in the prefiltered nonresidue class (excluding 2, 3, 7), 405,440 pass the residue-degree sieve. The independent \(X^9-1\) and direct \(S_9\) scans agree on exactly the following support:

| \(p\) | leading exponent/digit | order | residue | lifted value modulo \(p^2\) |
|---:|---:|---:|---:|---:|
| 199 | 3, 6 | 9 | 58 | 16,517 |
| 1,439,107 | 1, 36 | 3 | 905,709 | 1,640,547,441,432 |
| 8,094,673 | 1, 6 | 9 | 7,744,183 | 24,960,037,520,922 |

Each value is a nonzero multiple of \(p\), and the sole support at each prime is linear. Exactly three lower odd rows flip the sign, so the upper 7-character of \(R_3 R_9\) is negative. This produces a genuine full-discriminant odd-valuation prime \(p>51{,}883{,}209\) with \((p/7)=-1\) and \(p\equiv1\pmod3\). The last restriction follows because otherwise the retained conductor degrees would be even as well. The other (3-cut) upper character at this degree is positive, by the optional full audit. The two examples therefore illustrate why one should choose between axes rather than assume either sign is automatically negative.

## Uniform consequence along two recurrent prime-power towers

We give a common argument to retain the **whole odd-support parity at a fixed cutoff**, not merely to retain one locally nonsquare witness. For the first example put \(n_a=49\cdot3^{2a}\), \(a_0=6\), \(B=n_{a_0}\), and choose the cut at 3. For the second put \(n_a=9\cdot7^{2a}\), \(a_0=4\), \(B=n_{a_0}\), and choose the cut at 7. In both, the retained tame degree stays fixed and the cut's raw sign remains positive (leading digit 1). Write \(q\) for the cut prime in either tower.

For each \(p\le B\) relevant to the lower-sign audit, retain a neighborhood of the anchored fractional phase \(\theta_p(a)=\{\log_p n_a\}\). Apart from the supporting primes, it suffices to preserve the leading digit, an interior condition: if \(p\nmid B\) then \(B/p^E\) is not an integer at its anchor exponent \(E\ge1\); for the ramified exception \(p=3\) in the second tower, the anchor has \(v_3(B)=2<16=E\), so its digit-1 condition is also interior. The prime 2 and the primes forced even by residue degree do not need any phase constraint.

At each supporting prime, preserve the first two digits as closely as possible. If the anchor exponent \(E_0\ge2\), \(B/p^{E_0-1}\) is not integral, so the first two digits are interior. At all sufficiently large heights the leading normalized constant vanishes modulo \(p^2\), as it already did at that anchor. The truncated harmonic polynomial in the first-two-digit evaluation is therefore unchanged. If \(E_0=1\), the expression determining the second digit is exactly the endpoint \(B\): choose a small **two-sided** interval so that the nearby truncation has either \(B-1\) or \(B\) terms. At later heights the constant \(p\) disappears; the last omitted term on the lower side is \(pX^B/B\). In each of our supported rows the root has order \(d\mid B\) and \(p\equiv1\pmod d\). Thus neither the changing Frobenius exponent in the two-digit evaluation nor the last monomial at the endpoint moves this root or its phase. If the anchored value is \(\lambda p\), the new possible normalized values at that same lift are \((\lambda-1-B^{-1})p\) at \(B-1\) and \((\lambda-1)p\) at \(B\), modulo \(p^2\). The two normalized residues are:

| anchor | endpoint prime | left residue | right residue |
|---|---:|---:|---:|
| \(5103^2\) | 11789 | 10,084 | 1,224 |
| \(7203^2\) | 1439107 | 542,443 | 1,139,975 |
| \(7203^2\) | 8094673 | 5,069,311 | 3,083,513 |

All are nonzero. The other supporting prime 199 in the second tower has an interior two-digit interval and retains its recorded value. The support set modulo \(p\) in each row remains unchanged because the leading digit has not moved and Frobenius permutes the tame roots.

Include the dyadic coordinate \(\{\log_2 n_a\}\) near its strict Q3 anchor. The neighborhoods just constructed are **two-sided**, containing the anchor vector. They are a fixed finite open box for a torus rotation by \((2\log_p q)_p\), together with \(2\log_2 q\). No logarithm independence is needed: every such box has syndetic returns within the compact orbit closure. Explicitly, the positive orbit is dense in its whole compact subgroup by recurrence to zero, so for each point one of its forward iterates lies in the nonempty open box. The inverse images under the forward iterates form an open cover; a finite subcover gives bounded gaps. Hence these conditions hold at infinitely many strict-Q3 exponents in each tower (positive lower density in exponent; no practical return bound is claimed).

For the first tower the lower audit at the fixed cutoff still has odd total from one known prime \(11789\); for the second it still has odd total from the three distinct primes \(199,1439107,8094673\). The raw cut sign remains positive, so in each case there is a **distinct additional** odd-valuation prime \(p>B\) in the cut's inert sector. Thus along the first tower there are at least two distinct odd witnesses and along the second at least four. The bound \(B\) equals the degree only at the corresponding anchor. At later degrees it is a fixed lower bound, not a new above-degree claim; the proof also does not claim the unknown prime varies with the exponent.

## Replay and verification

```sh
python3 -m pip install python-flint==0.9.0
python3 Yamamura/Research/check_opposite_inert_upper_block.py --controls
# Optional higher-cost exact positive-character control:
python3 Yamamura/Research/check_opposite_inert_upper_block.py --7203
lake exe cache get
lake env lean Yamamura/Research/OppositeInertUpperBlock.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The controls at \(21^2,1323^2,7203^2\) have positive upper 3-symbol; \(21^2\) also gives a negative upper 7-symbol. The complementary positive-axis controls show that the extraction is not automatically negative. Lean checks the opposite-residue prime extraction, parity elimination of all complementary orders, the complete-block-and-tail summation identity, and the anchor integer residues. The actual finite scan and lift, the cyclotomic norm/valuation linkage and the torus recurrence are exact external arithmetic and written mathematics, not a linked target proof. The remaining task is to force a useful upper-axis sign or some other noncancelling witness uniformly at every unresolved Q3 degree.

Recorded full exact replay (`--controls --7203`): Python 3.12.16, python-flint 0.9.0, 144.3 s wall time, 75,164 KiB peak RSS. Lean and Mathlib 4.36.0: 8 unit tests passed, 4,196 build jobs passed, both the research module and fixed target passed kernel replay. The verifier reports 6 direct and 2,901 transitive imports for the research module; the fixed target is unchanged and stays open.

## Lean verification status

`Yamamura.Research.OppositeInertUpperBlock` compiles under Lean 4.36 and is kernel-checked: the abstract signed extraction/parity and block-fold identities, even-degree forcing on the three/seven axes, and odd-prime survival under opposite upper residues. Registered as graph node `opposite-inert-upper-block-input`. The full cyclotomic argument, residue-gcd scans, and uniform witness selection remain unformalized.
