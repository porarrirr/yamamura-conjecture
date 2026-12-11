# Primitivity of the three actual nested square-degree packets

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7624029524)), #340/#539/#623/#652. #340 concerns coset-projected content; here the new claim is that the **unprojected** lower packet has no rational-prime content at any odd-square degree. This also eliminates a potential source of cancellation inside the lower packet at prime roots.

Let \(s\ge3\) be odd (not necessarily prime), \(n=s^2\), \(A=L_nF_n\) with \(L_n=\operatorname{lcm}(1,\dots,n)\), and \(S_m=(X^m-1)/(X-1)\). In each of
\[
 \mathbb Z[X]/S_s,\quad \mathbb Z[X]/(S_n/S_s),\quad \mathbb Z[X]/S_n
\]
the remainder of \(A\) has coefficient gcd one. This is a statement about the element in the corresponding integral polynomial quotient, **not** a claim that its integer resultant is 1 or nonsquare.

## Above degree: the lower-packet interpolation obstruction

Fix a prime \(p>n\). If the entire lower packet were zero in the residue quotient, the cyclic remainder of \(F_n\) modulo \(X^s-1\) would be a constant \(C\) times \(S_s\), since that remainder has degree at most \(s-1\). Its coefficients on classes \(i=1,\dots,s-1\) are
\[
 \sum_{j=0}^{s-1}\frac1{i+sj}=\frac{D'(i)}{D(i)},\qquad
 D(T)=\prod_{j=0}^{s-1}(T+sj).
\]
Thus \(D'-CD\) is divisible by \(P(T)=\prod_{i=1}^{s-1}(T-i)\). The quotient has degree at most one and its two leading coefficients determine it, including \(C=0\). Write \(d_j=[T^{s-j}]D\) and \(a_j=[T^{s-1-j}]P\) (zero if the indicated degree is negative). Then
\[
 D'-CD=(-CT+s-C(d_1-a_1))P.
\]
For \(j=2,3,4\), comparing \(T^{s-j}\) gives \(C z_j+w_j=0\), where
\[
 z_j=-d_j+a_j+(d_1-a_1)a_{j-1},\qquad
 w_j=(s-j+1)d_{j-1}-s a_{j-1}.
\]
These comparisons are valid at \(s\ge5\). In terms of \(e_j=e_j(0,1,\ldots,s-1)\), the coefficients are \(d_j=s^j e_j\) and \(a_j=(-1)^j e_j\). Newton's identities give the four explicit \(e_j\) displayed in the Lean file, and then the elimination identities
\[
\begin{split}
 576(z_3w_2-w_3z_2)&=s^3(s-2)(s-1)^3(s+1)^2\,U(s),\\
 11520(z_4w_2-w_4z_2)&=s^4(s-3)(s-2)(s-1)^3(s+1)^2\,V(s),\\
 U(T)&=3T^4-3T^3+7T^2-5T+2,\\
 V(T)&=15T^5-55T^4+65T^3-97T^2+60T-12 .
\end{split}
\]
Since \(p>s^2\), the rational coefficient denominators and factored powers are all units. Hence \(p\mid U(s),V(s)\). Their explicit integral Bézout combination is 58528, equal to \(32\cdot31\cdot59\), so \(s\ge9\) is impossible. At \(s=5,7\) the two eliminants have gcd 4, also impossible. At \(s=3\) the cyclic integral coefficients are \(4060,3510,2079\), with primitive differences. No above-degree prime divides the lower remainder.

For the complementary packet above degree there is a shorter argument: every zero of \(F_n\) among the distinct \(n\)-th roots other than 1 is at least double, by \(F_n'=S_n\). The complementary packet alone has \(n-s\) distinct roots, and \(2(n-s)>n\); neither it nor the full packet can vanish on its entire root set.

## At or below degree, including ramification

If \(p\le n\), write \(e=\lfloor\log_p n\rfloor\), \(b=\lfloor n/p^e\rfloor\). The residue of \(A\) is a unit multiple of \(h_b(X)^{p^e}\), where \(h_b(X)=\sum_{j=1}^b X^j/j\) is over \(\mathbb F_p\), and \(h_b/X\) has degree \(b-1\).

If \(p\nmid s\), then \(b<s\): for \(p\le s\), \(b<p\); for \(p>s\), \(e=1\) and \(n/p<s\). The \(s-1\) distinct lower roots therefore cannot all be zero; nor can the larger complementary or full packet.

If \(s=p^a m\), \(p\nmid m\), \(a\ge1\), then \(S_s\bmod p=(X-1)^{p^a-1}S_m^{p^a}\). Divisibility by it requires \(h_b\) to vanish at **all** \(m\)-th roots, including 1. Here \(b=m^2/p^{e-2a}\) rounded down, so if \(p\le m^2\) then \(b<m\) by the previous size comparison applied to \(m\). If \(p>m^2\), \(b=m^2\). For \(m=1\), \(h_b=X\) is already a unit at 1. For \(m>1\), vanishing at all \(m\)-th roots would make every cyclic coefficient zero. The preceding logarithmic-derivative argument with \(s=m\) and \(C=0\) would force \(D'=mP\); the next coefficient difference is \(m^3(m-1)/2\ne0\bmod p\), a contradiction. The complementary and full packets both have as distinct residue roots **all** \(m^2\)-th roots (including 1), and \(b\le m^2\), so each is excluded directly by degree. This proves the claim at every prime.

## Consequences for the odd valuation route

For prime \(s=q\), the lower algebraic value \(L_{q^2}F_{q^2}(\zeta_q)\) is primitive in the integral cyclotomic basis. If \(p\ne q\) and \(\operatorname{ord}_q(p)=(q-1)/2\), there are exactly two lower Frobenius orbits. At most one can be marked, so the lower normalized resultant valuation is \(0\) or \(((q-1)/2)v\) for one orbit depth \(v\). For \(q\equiv3\bmod4\) and odd \(v\) this means **no lower self-cancellation**. At an order-jump prime the upper packet is a unit by #623 (or the explicit regions in #652), so the full normalized valuation is then odd.

For a safe prime \(q=2r+1\) with \(r\) an odd prime, push the lower element down to the quadratic subfield \(E=\mathbb Q(\sqrt{-q})\) by relative norm. Its rational coefficient content is supported only at primes \(p\equiv\pm1\bmod q\). At order \(r\), the two split primes of \(E\) are its two lower orbits, so the relative norm cannot vanish at both. At order \(2r\) the residue orbit is full and hence not marked at all. The remaining orders 1 and 2 correspond to \(\pm1\); at \(q\) the normalized monomial is a unit. This is a restriction on the lower relative norm, not the full product of relative norms from both conductors.

The independently evaluated strict-Q3 point \(n=49\), \(p=88725463\) has one lower linear root \(63470053\), first divided value \(4964983\), and unit upper packet (order changes \(1\mapsto7\)). It illustrates complete isolation at a chosen prime, not an existence result for the half-order sector. The unresolved pointwise step is to force an odd-depth lower orbit at a safe prime, to rule out cross-conductor parity cancellation where order does not jump, or to find a separate global obstruction.

## Verification

    python3 Yamamura/Research/check_lower_packet_primitive.py
    python3 scripts/verify.py

Exact Python/FLINT checks cover 48 symbolic interpolation row families, 50 odd roots with all three actual integral remainders, 74 normalized ramified source rows, and the independent \(p^2\) evaluation at \(n=49\). Lean verifies the two coefficient determinant identities, the integral Bézout identity and divisor consequence, and the complementary root-count inequality. The actual polynomial and local-field linkage is the written proof, not a kernel-verified discriminant theorem.
