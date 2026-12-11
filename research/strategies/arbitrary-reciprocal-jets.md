# Reciprocal jets outside the highest harmonic band

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7621625255)), #107/#526/#644/#647/#648. Credit #648 for the highest-band base case. This extends its identity to **arbitrary** bands (including depth one) and closes actual inverse-pair valuation trees outside that band. It is not a selector for all prime-square degrees.

## Exact complete-block correction

Let \(p\) be odd, \(1\le b<p\), \(b p^e\le n<(b+1)p^e\), \(p\nmid n\), \(e\ge1\), and \(r=\lfloor n/p^{e-1}\rfloor-bp\). Suppose \(\alpha,\alpha^{-1}\ne1\) are both roots of \(h_b(X)=\sum_{j=1}^b X^j/j\bmod p\); for actual marked factors their orders also divide \(n\). Let \(\zeta\) be the Teichmüller lift of \(\alpha\), \(y=\sigma^{-1}\alpha\) the inverse residue Frobenius, \(H=h_{p-1}(y)\), \(S_b(\alpha)=\sum_{a=0}^{b-1}\alpha^a\), and \(A_b=h_b(\zeta)/p\bmod p\). The normalized first digit of \(p^e F_n(\zeta)\), after untwisting \(\sigma^e\), is
\[
 J_r=A_b+\mathbf{1}_{e=1}+H S_b(\alpha)+\alpha^b h_r(y).
\]
Indeed terms with denominator valuations \(e,e-1\) alone contribute; the latter have \(b\) entire \(p\)-blocks before the partial block of size \(r\). Define
\(C(\alpha)=\alpha^{-b}(A_b+\mathbf{1}_{e=1}+H S_b(\alpha))\),
\(M_r(\alpha)=\alpha^{-b}J_r=C(\alpha)+h_r(y)\), and
\[
 K(\alpha)=C(\alpha)+H-\alpha C(\alpha^{-1}).
\]
The finite logarithm satisfies \(\alpha h_r(y^{-1})=h_{p-1-r}(y)-H\) and \(\alpha h_{p-1}(y^{-1})=-H\) by reversing \(j\) modulo \(p\). Consequently
\[
 \alpha M_r(\alpha^{-1})-M_{p-1-r}(\alpha)=-K(\alpha),\qquad
 K(\alpha^{-1})=-\alpha^{-1}K(\alpha).
\]
For nonzero paired entries put \(x=M_r(\alpha)\), \(v=M_{p-1-r}(\alpha)\). The two opposite products, multiplied by \(\alpha\), are \(x(v-K)\) and \(v(x-K)\), so their difference is \(K(v-x)\). At a self-reciprocal midpoint the relative norm argument of #648 holds verbatim: for the odd-order square root \(\beta^2=\alpha\) and involution \(\tau(\alpha)=\alpha^{-1}\), the half trace \(t\) of \(M_r/\beta\) and \(u=K/(2\beta)\) give relative norm \(t^2-u^2\). Nonzero \(K\) forces survival at the first digit. This does not prescribe the sign of the actual \(t^2-u^2\).

If the **entire** marked set is reciprocal and all reflected jets vanish with all \(K\ne0\), then all actual marked valuations are one. The product of their angular residues has class \([P_0(1)]\), \(P_0=\prod_{\alpha\ {\rm marked}}(X-\alpha)\): the ratio \(K(\alpha)/(1-\alpha)\) is inversion invariant and its product over unordered inverse pairs is Frobenius invariant. Thus the full local unit class is the actual regular complement multiplied by \(P_0(1)\), not necessarily square outside the highest band. The present bounded scan did not find a simultaneous reflected-vanishing example; this is a conditional criterion only.

## Fast exact high digits

The stable digit calculation can be implemented at precision \(k\le e\) without looping to \(n/p^{e-k+1}\). For a single relevant stratum with modulus \(p^m\) and power base \(a\), split the upper index \(J=Bp+R\). For complete blocks expand
\[
 (p\ell+i)^{-1}\equiv\sum_{j=0}^{m-1}(-p)^j\ell^j/i^{j+1}\pmod{p^m},\qquad 1\le i<p .
\]
The complete contribution is \(\sum_j(-p)^j(\sum_{i=1}^{p-1}a^i/i^{j+1})W_j(B)\), where \(W_j(B)=\sum_{\ell<B}\ell^j(a^p)^\ell\). Add the \(R\) partial terms directly. Binary concatenation of blocks computes all moments in \(O(m^2\log(B+1))\) ring operations. An independent computation expands \((1-(a^p)^B(1+T)^B)/(1-a^p(1+T))\) and converts falling factorials to powers when \(1-a^p\) is a unit. This independently checks the moments of all deepest certified cells; naive direct sums are used on the overlapping small precisions. The method holds in unramified quotient rings as well; the large-precision implementation here is for split roots.

## Exact outcomes

The scan uses primes \(5\le p<340\), \(3\le b\le p-2\) (and \(b\le64\) for \(p>100\)), and all odd-order reciprocal factor pairs of \(h_b/X\). It finds 11 inverse classes and verifies 693 stable reflected identities plus 66 direct source-polynomial checks at depths one and two. Nine classes have nonzero complete-block contributions. Dropping that contribution gives the **wrong actual midpoint sign** at \((p,b)=(17,7),(37,30),(179,60)\).

The exact whole-resultant midpoint controls all have normalized valuation 2. The checker isolates an odd-root congruence class at each control which preserves the entire marked set and the regular complement (fix the root modulo \(2p\) and the lcm of \(p^f-1\) across harmonic residue degrees \(f\)). At sufficiently large heights, every digit cell repeats on infinitely many strict-Q3 degrees of that congruence class: the root interval grows like \(p^{e/2}\) times a fixed positive constant, and irrational rotation of \(e\log_2 p\) returns any interior phase to Q3.

For \(p=59,b=29\) the first grid has 32 nonsquare-unit cells and 26 square cells; the sole unresolved prefix \(r=55\) has all 59 children odd-valued. For \(p=179,b=60\), the first grid has 87 nonsquare-unit cells, 90 square cells and two unresolved cells \(r=29,71\). The two split marks are \(X+136,X+154\). The exact refinement completely closes the tree at **precision 16**. As proportions of the normalized base-\(179\) interval inside this marked branch, approximately 1.1018% are odd-valued, 48.6111% have even valuation and nonsquare unit, and 50.2871% are locally square. These are weighted cell sizes, not a claim about the density of all Q3 degrees. The independent congruence and interval construction produces actual strict-Q3 anchors out to the deepest leaf, including two with identical individual normalized valuations \(1,15\) but opposite full units: 22 is square and 28 is nonsquare modulo 179. Both have \(e=134\) and dyadic index \(K=1008\); the exact roots are printed by the checker.

Replay:

    python3 Yamamura/Research/check_arbitrary_reciprocal_jets.py
    python3 scripts/verify.py

Exact Python/FLINT replay takes about 8.0 s, including 540 direct moment comparisons, independent generating-function moment replays in the complete high-depth tree, and both actual depth-16 anchors. Eight tests and the ordinary Lean verifier pass (4,196 jobs and both replays). Lean checks algebraic identities for the defect, pair products and truncated inverse; it does not certify the full p-adic linkage or exhaustive digit trees. Remaining: a usable degree-dependent prime for each prescribed root, not just a resolution within a known marked branch.
