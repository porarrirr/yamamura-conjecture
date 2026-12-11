# Pure ramified rootwise precision does not glue in the integral packet

Refs #1 and the companion [mixed descent](../strategies/mixed-ramified-block-descent.md).

The monic mixed quotient permits exact integral block cancellation, but one cannot replace a pure-root closeness condition by the same precision in the integral pure packet \(\mathbb Z_p[X]/S_{p^J}(X)\). That packet is not the product of the maximal orders of its separate cyclotomic factors.

**False assertion.** With the notation of the mixed descent, the actual difference \(p^{e+J}F_n-C(X^{p^{J-r}})\) has remainder divisible by \(p^{e+r+1+\lfloor(r+1)/2\rfloor}\) in the monic remainder basis modulo \(S_{p^J}\).

**Strict-Q3 counterexample.** Take \(M=81,p=5,J=4,r=1\), so \(n=50625=225^2\), \(e=2\) and the claimed precision is 5. The coefficient at \(X^{25}\) of the pure-packet remainder is **625 modulo \(5^5=3125\)**. Yet all four remainders obtained separately modulo \(\Phi_{5^h}\), \(1\le h\le4\), vanish modulo \(5^5\). Both statements use the true normalized harmonic coefficients, not arbitrary synthetic inputs. The terminal constant already has valuation \(e+J=6\), so dropping it does not change the counterexample.

The safe substitute is rootwise precision in the separate local integer rings (enough for the product ratio of 1-units). It does not justify a whole pure-packet equality of multiplication matrices or of truncated cokernels. The actual mixed quotient congruence is unaffected.

Replay: `python3 Yamamura/Research/check_mixed_ramified_descent.py --extended` (python-flint 0.9.0), function `pure_order_counterexample`.
