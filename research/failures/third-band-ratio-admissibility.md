# Ratio-order candidates do not ensure band admissibility

Refs #1, #93, #174, research/strategies/third-band-ratio-order.md.

Rejected auxiliary claim: every odd square n with negative Jacobi(22,|W_((n-1)/2)|) admits p>13 and e>=1 in band 3 with alpha^n=beta^n and (22/p)=-1, where W_0=1,W_1=-1,W_(j+2)=-5W_(j+1)-16W_j and alpha,beta are roots of 2X²+3X+6.

Counterexample n=81: the Jacobi sign is -1, but the sole eligible prime power p^e with p>13 is 23 (e=1). Direct exponentiation in F_23[X]/(X²+3X/2+3) shows alpha^81 is not scalar, so the ratio-order condition fails. This does not exclude other bands or other third-band criteria; it is not a counterexample to Yamamura.

Replay: python3 Yamamura/Research/check_third_band_ratio_order.py. Python 3.13.5/SymPy 1.14.0 local exact replay passed; Lean/repository harness not run.
