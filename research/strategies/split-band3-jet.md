# Split singular Band-3 angular jets, including the repeated root

Refs #1, #256, #590, #605, #642–#644. This is the complementary tame **linear-root** branch, rather than the inert quadratic in #643 or the regular offsets in #590. The [published resultant identity](https://math.colgate.edu/~integers/z39/z39.pdf), §1, is the global linkage.

## Exact classes at one, two, or a repeated harmonic root

Take odd \(s\), \(n=s^2\), \(p\ge5,\ p\nmid n\), \(P=p^e\), \(3P\le n<4P\). Put \(S_n=(X^n-1)/(X-1)\), \(G=P F_n\), and \(H=X^2+3X/2+3\). Then \(G\bmod p=(XH/3)^P\); the rational discriminant class is that of \(\operatorname{Res}(S_n,G)\). A marked root means a nonidentity root of \(H\) with \(a^n=1\). Its lifted value \(g_a=G(\zeta_a)\), with \(\zeta_a\) its Teichmüller lift, is an actual factor of the resultant since \(S_n\bmod p\) is separable. The following formulas include the nonsingular complement, not just the individual vanishing factors:

* If \(H=(X-a)(X-b)\) splits into distinct roots and only \(a\) is marked, the exact complementary residue is
  \[
    3^{2-n}\frac{n S_n(b)}{a^2(a-1)(b-a)}.
  \]
  The product of the remaining roots of \(S_n\) is \(1/a\). Their signed products of differences at \(a,b\) are \(-S_n'(a)\) and \(-S_n(b)/(b-a)\); the signs cancel, and \(S_n'(a)=n/(a(a-1))\). The whole squareclass is consequently \([3(a-1)(b-a)S_n(b)g_a]\), with \(S_n(1)=n\) used when \(b=1\) (the \(p=11\) exception).
* If both distinct roots are marked, the complement is \(3^{3-n}8n^2/3861\), by the two-derivative computation of #643, valid here also. The class is \([858 g_a g_b]\). In particular both valuations being odd does **not** prove an odd valuation in the whole discriminant.
* At \(p=13\) the harmonic root \(a=9\) repeats and has order 3. If it is marked, \(S_n\) still has it only once. The complement is \(3^{2-n}a^{-1}S_n'(a)^2\); its character is that of \(3/a=a\), a square since \(a\) has odd order. The class is simply \([g_a]\). Treating the double harmonic root as two marked roots would falsely double both the valuation and the angular bit.

The full valuation is \(\sum_a v_p(g_a)-e(n-1)\) over the distinct marked roots. For \(n=q^2,\ p>q\), necessarily \(e=1\), and any marked linear root has exact order \(q\) (order \(q^2\) is too large for \(p-1\)). Thus \(p=1+2kq\), and every marked linear root lies in the lower cyclotomic packet. The top packet is a unit: a nontrivial root of \(\Phi_{q^2}\) cannot be among the marked roots. At a single marked root with nonzero first digit, this gives a full odd discriminant valuation, not an isolated factor that might cancel.

## Stable digits and actual paired cancellation

At fixed precision \(k\le e\), the value modulo \(p^k\) depends only on \(D_k=\lfloor n/p^{e-k+1}\rfloor\); each index with lower valuation vanishes, and \(\zeta_a^p=\zeta_a\). The increment across children \(pD_k+r\) from child 0 is \(p^k a^{pD_k}h_r(a)\), using \(h_r(a)=\sum_{j=1}^r a^j/j\). This applies to each of the two coordinates. The checker resolves 70 of 71 second-digit cells in the both-active \(p=71\) branch (roots 5 and 29, orders 5 and 35): 38 nonsquare angular units and 32 squares, all with even full valuation. Of the 71 children of the remaining cell, 70 have **odd** full valuation. At the repeated root for \(p=13\), 12 of 13 second-digit cells have odd valuation; of the remaining cell's 13 children six are even angular witnesses, four actual local squares, and three require more precision.

Exact strict-Q3 controls:
* \(s=10045,\ p=71\): two depth-one jets, angular witness. \(s=81305\): two depth-one jets with units 53 and 21, both nonsquares at 71, but the complement is square and these signs cancel. \(s=673015\): depths 1 and 2, so the full valuation is odd.
* At \(p=13\), \(s=315\) gives odd valuation; \(s=14589\) and \(14655\) give depth two with unit characters square and nonsquare, respectively. These isolate the genuinely repeated harmonic root.

Each control extends to infinitely many strict-Q3 odd squares, not necessarily prime roots: take \(s_a=s p^a+2m\), with \(m=35\) at 71 or \(m=3\) at 13. The roots stay in the required residue classes and coprime to \(p\), and the known terminal prefix stays fixed as \(s_a^2/p^{2a}\to s^2\) strictly inside its cell. Recurrence of \(2a\log_2 p\bmod1\) preserves the strict dyadic quartile infinitely often.

## Exhaustive finite prime-square search and exact jets

For odd primes \(q\le20000\) with \(q^2\) in strict Q3, scan all above-root Band-3 primes with \(p\equiv1\bmod 2q\). There are 445 roots and 17,745 such prime tests. There are eight marked pairs \((q,p)\), always with exactly one marked root. Two simultaneous marks are not excluded by this finite search beyond its bound.

For the tail \(r=q^2-3p\), the first normalized digit is
\[
 1+\frac{\zeta+\zeta^2/2+\zeta^3/3}{p}
 +(1+a+a^2)h_{p-1}(a)+a^3 h_r(a)\pmod p.
\]
Use the binomial identity for the full finite log and, for long tails, \(h_r(a)=h_{p-1}(a)+a h_{p-1-r}(a^{-1})\). The independent implementation constructs \(\zeta\bmod p^2\) by a Newton step on \(X^q=1\) (rather than exponentiating the residue), and computes both finite logs without either shortcut. All eight first digits are nonzero and certify a full odd valuation \(1-(q^2-1)\):

| \(q\) | \(p\) | marked root | first normalized digit |
|---:|---:|---:|---:|
| 1847 | 923501 | 900010 | 192440 |
| 2677 | 1938149 | 439620 | 1554119 |
| 2689 | 1855411 | 911559 | 1025147 |
| 3623 | 3528803 | 1928284 | 943585 |
| 14221 | 58163891 | 30407853 | 15007092 |
| 14431 | 59109377 | 41483477 | 14845993 |
| 14437 | 62194597 | 19680338 | 1282258 |
| 15137 | 70508147 | 33279548 | 2493682 |

Replay from the root:
\[
\texttt{g++ -O3 -std=c++17 Yamamura/Research/check\_split\_band3\_tail.cpp -o /tmp/band3-tail}
\]
and then run \(\texttt{python3 Yamamura/Research/check\_split\_band3\_jet.py /tmp/band3-tail}\), \(\texttt{python3 scripts/verify.py}\). Python checks dense FLINT complementary resultants for each branch, Hensel evaluations and both source-degree controls for the first two prime-square rows. Lean checks the first-level finite arithmetic and explicit anchors; the general local linkage and the finite search are not Lean theorems. Next: an unconditional pointwise existence theorem for a split or regular witness at every prescribed prime root, not merely detection when a rare singular probe exists.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.SplitBandThreeJet` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.SplitBandThreeJet` compiles under Lean 4.36 and is kernel-checked: paired squareclass cell counts, the repeated-13 control, anchor parity certificates and the prime anchor quartile range behind the split Band-3 jet resolution. Registered as graph node `split-band3-jet-input`. The full digit-tree pruning argument remains unformalized.
