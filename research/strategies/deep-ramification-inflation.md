# Exact mixed wild norm classes from the first finite-dilogarithm jet

Refs #1, #58, #137, #344, #440, #512, #567, #629. The inverse-Frobenius finite-dilogarithm correction and complete geometric cancellation in a fixed integral quotient precede this work. The delta here is the **exact first ramified variation, for every mixed height**, and the resulting individual norm squareclass even for arbitrarily deep tame centers.

## Statement

Let $p\ge5$ be prime, $N=mp^k$ with $p\nmid m$, $k\ge1$, and take a nonidentity $m$-th root $\alpha$ in an unramified extension, of residue degree $f$. Let $\beta$ have primitive order $p^\ell$ with $1\le\ell\le k$, and $s=k-\ell+1$. Write
$$
 D_\alpha=p^k F_N(\alpha),\quad
 H_i(X)=\sum_{j=1}^{p-1}X^j/j^i,\quad
 u=\begin{cases}
 1 & H_1(\bar\alpha)\ne0,\\
 2 & H_1(\bar\alpha)=0,\ \bar\alpha\notin\mathbb F_p,\\
 3 & H_1(\bar\alpha)=0,\ \bar\alpha\in\mathbb F_p .
 \end{cases}
$$
The $H_i$ in this test are over $\mathbb F_p$. Then
$$
 v_p(p^k F_N(\alpha\beta)-D_\alpha)=2s+u/(p-1).
$$
The mixed factor indexed by the Frobenius orbit of $\alpha$ and the whole primitive $p^\ell$ packet has class $[1]$ if $v_p(D_\alpha)\le2s$, and $[p^{uf}]$ if $v_p(D_\alpha)\ge2s+1$. In particular **its unit is always a square**, even if its valuation is odd. The class from all wild heights for this tame orbit is $[p^{uf c}]$, where the number of active heights is
$$
 c=\min(k,\max(0,\lfloor(v_p(D_\alpha)-1)/2\rfloor)).
$$
If $D_\alpha=0$, take every height active for this mixed-only assertion. The unramified tame factor itself is not being assigned a squareclass by this rule. This reduces all mixed angular work to that tame factor, and reduces all mixed valuation parity to the valuations of tame centers and one residual jet test. The pure center is separate (#58, #512).

## Denominator boxes and exact fractional variation

For a denominator with valuation at least $\ell$, the difference vanishes term by term. At a remaining layer $j=p^{k-a}v$ with $p\nmid v$ ($a\ge s$), write $v=i+p^a q$, where $1\le i<p^a$, $p\nmid i$ and $0\le q<m$. Put $y=\alpha^{p^k}\ne1$. Both the ramified and center sums share the exact factor $\sum_{q=0}^{m-1}y^q=0$ in the leading inverse-denominator coefficient. In particular that entire layer is divisible by $p^{2a}$ in the valuation ring. Layers $a>s$ therefore vanish modulo $p^{2s+1}$.

At $a=s$ one may expand $(i+p^s q)^{-1}\equiv i^{-1}-p^s q i^{-2}\pmod{p^{s+1}}$. The first moment is $\sum_{q<m}q y^q=m/(y-1)$, a unit. With $b=\alpha^{p^{\ell-1}}$, $\pi=\beta^{p^{\ell-1}}-1$ and $L_s(X)=\sum_{1\le i<p^s,\ p\nmid i}X^i/i^2$, the difference is therefore
$$
 -p^{2s}\frac{m}{y-1}\bigl[L_s(b(1+\pi))-L_s(b)\bigr]\pmod{p^{2s+1}}.
$$
Here $v_p(\pi)=1/(p-1)$. Modulo $p$, $L_s(X)=H_2(X)\sum_{q=0}^{p^{s-1}-1}X^{pq}$. The second factor is nonzero at $\bar b$ (its geometric numerator and denominator are both nonzero), and its first variation in $\pi$ has order at least $p$. Thus the first nonzero jet comes from $H_2$. The identities $X H_2'=H_1$ and $(X-1)H_1'=X^{p-1}-1$ show the three cases: if $H_1$ is nonzero use the first derivative; otherwise $H_1'$ is nonzero exactly at nonsplit $\bar b$; in the remaining split case $(\bar b-1)H_1''(\bar b)=(p-1)\bar b^{p-2}\ne0$. This gives jet orders 1, 2 and 3 respectively, as $2!$ and $3!$ are nonzero. Frobenius from $\bar\alpha$ to $\bar b$ preserves the case. Every jet order is strictly below $p-1$, giving the asserted exact valuation with no possible cancellation from the remainder of integer precision $2s+1$.

## Norm class descent

The tame center has integer valuation. If it dominates the fractional term, every value equals $D_\alpha$ times a principal unit, so its norm contributes a square (wild degree $\varphi(p^\ell)$ is even). Otherwise each value is $p^{2s}c_0\pi^u$ times a principal unit for an unramified unit $c_0$ given by the leading coefficient. The first two factors have square norm to the tame field, and $\operatorname{Norm}(\pi)=p^{p^{\ell-1}}$: each primitive $p$-th root occurs $p^{\ell-1}$ times and $\Phi_p(1)=p$ with even degree. The further norm from the unramified field raises the rational factor to $f$. Principal units give square norm over $\mathbb Q_p$ for odd $p$. Counting the active inequalities yields the formula above.

## Exact controls and limitations

Eight evaluations use the original denominators, monic tame reduction and an independent Eisenstein basis for $\Phi_{p^\ell}(1+\Pi)$, checking orders 1, 2 and 3 at two choices of $s$ and several actual $k,\ell$. The split order-three jet occurs at $p=59$ in a primitive conductor-29 residue; a nonsplit odd-degree order-two control occurs at $p=227$ in a degree-three factor and is a jet control, not a claim of a deep center there. The bounded finite-field grid through $p=257$, odd torsion and residue degrees at most six, checks 37 nonsplit and 16 split $H_1$-zero jets. Twelve exact mixed integer resultants independently check square units in shallow cases.

For an actual deep branch, take $p=11$, $m=475$, $\bar\alpha=3$ of order five. For $k\ge4$, the center has $p^{-3}D_\alpha\equiv2\bmod11$ and $u=f=1$. Thus exactly the top primitive packet contributes $[11]$ for this tame orbit, regardless of the other conductors. This is **not** a whole-discriminant witness. The center control is computed at $k=4$ from original denominators, independently comparing the box expansion through precision $p^4$. For $k\ge4$ this precision is constant: only the first three denominator bands remain, the latter two have precision at least $p^4$ by the complete box cancellation, $\alpha^{11}=\alpha$, and $p^k$ vanishes modulo $p^4$.

Lean checks the field-jet trichotomy and active-threshold arithmetic. The rational valuation, norm and whole-angle reduction are written proofs, not an integrated Lean endpoint.

```sh
python3 Yamamura/Research/check_deep_ramification_inflation.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Next, combine this exact mixed-packet formula with the surviving tame angular norm and the pure factor, or obtain a pointwise selector; no all-degree conclusion is claimed.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.DeepRamificationInflation` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.DeepRamificationInflation` compiles under Lean 4.36 and is kernel-checked: the field jet trichotomy, integer threshold implications, and packet-count arithmetic behind the mixed wild norm squareclass classification `v_p=2s+u/(p−1)`. Registered as graph node `deep-ramification-inflation-input`. The valuation/norm descent and Eisenstein linkage remain unformalized.
