# Higher-depth pure cyclotomic tail and the relative norm

Refs #1, #311/#322 (prime-square actual norm ratios), #569 (pure ramification). The [published discriminant reduction](https://math.colgate.edu/~integers/z39/z39.pdf) identifies the norms. Here the new term is the correction between the **actual upper norm and its decimated lower model**, at every prime-power depth; the decimated model is **not** the actual lower conductor evaluation used in #311. No pure-local nonsquare or global noncancellation is claimed.

## An exact tail valuation

Let \(q\) be odd prime, \(m\ge2\), \(n=q^m\), \(\zeta\) primitive of order \(q^m\), and \(\eta=\zeta^q\). Use \(K=\mathbb Q_q(\zeta)\), \(L=\mathbb Q_q(\eta)\), \(\pi'=\eta-1\), and \(\lambda=[L:\mathbb Q_q]=(q-1)q^{m-2}\). Valuations are normalized by \(v_q(q)=1\). Set
\[
 A=q^mF_{q^m}(\zeta),\qquad
 B=q^{m-1} F_{q^{m-1}}(\eta)+q^m-q^{m-1},\qquad
 U=(A-B)/q^m.
\]
Both \(A,B\) are units, and \(U=\sum_{1\le j<q^m,\ q\nmid j}\zeta^j/j\). Write \(T=q^{m-1}\), \(S_k=\sum_{r=0}^{T-1}r^k\eta^r\), and \(W_j=\sum_{a=1}^{q-1}\zeta^a/a^j\). Expanding the actual denominators \(a+qr\) gives
\[
 U=\sum_{k\ge0}(-q)^k S_k W_{k+1},\qquad S_0=0 .
\]
Apply \(X\,d/dX\) to \((X^T-1)/(X-1)\) before evaluating at \(\eta\). This gives \(S_1=T/\pi'\), \(S_2=T^2/\pi'-2T\eta/\pi'^2\), and in general \(v_q(S_k)\ge m-1-k/\lambda\): in the Leibniz expansion the surviving terms differentiate \(X^T-1\) at least once and have denominator exponent at most \(k\).

Consequently \(U=-q^m(W_2+E)/\pi'\), where
\[
 E=(2q\eta/\pi'-q^m) W_3+E_2,\qquad v_q(E_2)\ge 2-2/\lambda.
\]
More precisely, \(E_2=bW_4+E_3\) with \(b\in L\), \(v_q(b)\ge2-2/\lambda\), and \(v_q(E_3)\ge3-3/\lambda\). For \(q\ge5\) the first two Taylor coefficients of \(W_2\) at 1 vanish modulo \(q\) and the quadratic coefficient is \(-1/2\bmod q\); this uses the sums of inverse first and second powers of \(\mathbb F_q^\times\). Hence \(v_q(W_2)=2/(q\lambda)\), strictly below the bound for \(E\). At \(q=3\), \(W_2(1)=2\bmod3\) is a unit. Thus the **exact** tail valuation is
\[
 v_q(U)=
 \begin{cases}
 m-1/\lambda,&q=3,\\
 m-(q-2)/(q\lambda),&q\ge5.
 \end{cases}
\]

## The first relative norm correction

Let \(C_{ij}=\sum_{a=1}^{q-1}a^{-i}(q-a)^{-j}\) and \(V=N_{K/L}(A)\). The trace of \(U\) is exactly zero since it contains only exponents not divisible by \(q\). Also \(\operatorname{Tr}(W_i W_j)=q\eta C_{ij}\). The equality \(C_{23}=q C_{33}/2\) follows by averaging the pair with \(a\leftrightarrow q-a\). The operator \(\operatorname{Tr}_{K/L}\) takes integral elements into \(q\mathcal O_L\), by the integral basis \(1,\zeta,\ldots,\zeta^{q-1}\) over \(\mathcal O_L\).

In the product for \(V\), the linear term drops and the quadratic term is \(-q^{2m}B^{q-2}\operatorname{Tr}(U^2)/2\). The remaining terms have valuation at least \(3(2m-1/\lambda)\). The Taylor expansion above gives an explicit leading expression:
\[
 \pi'^2(V-B^q)=-\frac{q^{4m+1}}2\,\eta C_{22} B^{q-2}+\mathcal E,
 \qquad
 v_q(\mathcal E)\ge
 \begin{cases}
 4m+2-1/\lambda,&q=3,5,\\
 4m+3-2/\lambda,&q=7,\\
 4m+4-3/\lambda,&q\ge11.
 \end{cases}
\]
For \(q=3,5\), use \(v_q(E)\ge1-1/\lambda\) and the trace divisibility. For \(q=7\), the \(W_2W_3\) trace gains another \(q\) by the paired identity, and the other error terms gain at least \(2-2/\lambda\) before tracing. For \(q\ge11\), \(C_{33}\) and \(C_{24}\) are divisible by \(q\) since the reciprocal sixth-power sum vanishes modulo \(q\). This raises the \(W_2W_3\) trace further, and raises the terms in \(W_3^2,W_2W_4\); all remaining terms have depth at least \(3-3/\lambda\) before tracing. The cubic and higher norm terms are strictly beyond these errors, even at \(m=2\).

If \(r=v_q(C_{22})\), this proves the exact relative valuation \(4m+1+r-2/\lambda\) at \(q=3,5\) (\(r=0\)), \(q=7\) (\(r=1\)), and \(q\ge11\) whenever \(r=1\) or \(2\). For \(q\ge11,\ r\ge3\), it proves at least \(4m+4-5/\lambda\). For \(q\ge7\), \(C_{22}\equiv\sum a^{-4}\pmod{q^2}\), by the denominator expansion and vanishing of the inverse fifth-power sum modulo \(q\). At \(q=37\), \(C_{22}\equiv6\cdot37^2\pmod{37^3}\), so the second-order moment exception is real.

## Consequences for the rational norm

The same correction compares the actual rational top norm \(N_{K/\mathbb Q_q}(A)\) with \(N_{L/\mathbb Q_q}(B)^q\). The normalized different of \(L\) has valuation \(m-1-1/(q-1)\), by the derivative of \(\Phi_{q^{m-1}}\) at \(\eta\). Thus \(v_q(\operatorname{Tr}_{L/\mathbb Q_q} x)\ge\lfloor v_q(x)+m-1-1/(q-1)\rfloor\): scale by the needed rational power of \(q\) and use the inverse different. Apply this to the linear norm term of \(V/B^q-1\), with all higher norm terms deeper. This proves rational congruences to precision \(q^{5m}\) for \(q\ge7\), \(q^{5m-1}\) for \(q=5\) and \(q=3,\,m\ge3\), and \(q^8\) for \(q=3,m=2\). The examples at larger depth can exceed these lower bounds.

At \(m=2\) the rational valuation is exact in the relative exact cases: \(4m+1+r-\mathbf1_{q=3}\). To see it, trace the relative leading term after dividing by \(B^q\). Replacing \(B^{-2}\) by 1 adds an error of valuation at least 1 above that term; this and the displayed error bounds trace at least one rational digit above the asserted exact value by the different bound. The leading trace is
\[
 \operatorname{Tr}_{L/\mathbb Q_q}\frac{\eta}{(\eta-1)^2}=-\frac{q^2-1}{12},
\]
obtained from the first two logarithmic derivatives of \((X^q-1)/(X-1)\) at 1. This is a unit for \(q\ge5\) and has valuation \(-1\) for \(q=3\). Thus the actual \(q=37,m=2\) decimation difference has rational valuation 11, versus 10 for the ordinary \(q\ge7,m=2,r=1\) case. This sharpens the correction term without substituting the decimated model for the actual lower norm.

## Replay and scope

The FLINT replay computes \(U\) from the original coefficients, the relative product independently over all \(q\) substitutions, the leading error and the absolute resultants. It uses the Eisenstein uniformizer basis to read exact rational valuations; distinct basis indices have distinct fractional weights. Twelve tests through \(q=37,m=4\) (maximum \(q^m=1369\), not all pairs) include the exceptional moment and depth-three/four controls. Run \(\texttt{python3 Yamamura/Research/check\_pure\_tail\_depth.py}\) and the ordinary project verifier. Lean covers the moment arithmetic, reciprocal pairing, noncollision of valuation weights, and the bound on higher product terms; the cyclotomic/trace linkage is written mathematics. First remaining obligation: relate the high-order decimated norm to the other **actual** conductor factors in a way that forces an odd rational valuation or nonsquare unit for each prescribed degree.



Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PureRelativeTailDepth` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.PureRelativeTailDepth` compiles under Lean 4.36 and is kernel-checked: the reciprocal pair identity, the distinct-weight non-cancellation theorem across uniformizer indices, cubic-term depth inequalities, ordinary controls and the exceptional 37 anchor. Registered as graph node `pure-relative-tail-depth-input`. The full pure relative tail depth bound remains unformalized.
