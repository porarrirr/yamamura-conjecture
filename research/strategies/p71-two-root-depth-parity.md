# Third-digit parity resolves an actual two-root collision at 71

Refs #1 (target/exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549150421), #315/#323/#338/#340/#341/#342/#348/#357/#360/#365/#367/#368/#372. Primary role: mathematical research. Credit #368 and the preceding unramified harmonic prefix/orbit work for the method. Latest PR listing reviewed through #372; requested strategy documents inspected, not every code patch or historical closed PR. Main strategy/failure directories contain only README files and the graph has no selected route. This is a partial theorem, not a universal proof.

## Exact statement

Let n=s² be an odd square, 71 not dividing s, e=floor(log_71 n)>=3, with leading three digits (3,t,u), 0<=t,u<71. Set L=lcm(1,...,n), A=L F_n, R_d=Res(Phi_d,A) for d|n,d>1. Then:
* If 5 divides s and 7 does not divide s, v_71(R_5)=1 and all other factors are units, for all t,u.
* If 35 divides s, then v_71(R_5)=1 always; v_71(R_35)=1 for t!=38, and equals 2 for t=38,u!=64. All remaining factors are units. Consequently for t=38,u!=64 the all-column row sum is 1 and P_n is not a rational square. The exceptional (38,64) cell is not decided by this theorem. For t!=38 the two odd entries cancel at 71; no global square conclusion follows.

These are statements about the complete actual valuation row, including arbitrary additional conductor factors and arbitrary positive exponents, rather than a statement about the independence of selected columns. In particular the second case handles an actual common prime by proving its two depths have different parity. The result is independent of RH/GRH and of the dyadic quarter, so applies in particular to the third one.

## Proof

Write p=71 and B=p^e F_n; A/B is a p-adic unit. Since p does not divide n the p-adic splitting field of X^n-1 is unramified; reduction maps its roots of unity injectively to residue roots. Modulo p, B(X)=H_3(X^(p^e)), H_3=X+X²/2+X³/3. In F_71[X],
    6 H_3(X)=2 X(X-5)(X-29).
The nonzero roots have exact orders 5 and 35, respectively (5^5=1, 5!=1; 29^35=1, 29^5!=1, 29^7!=1). There are no other nonzero zeros even over an algebraic closure. Frobenius preserves these roots. Thus only conductors 5 and 35 can have a nonunit evaluation, and within each conductor exactly one primitive root is singular when that conductor divides n. For a square n, d=5 or 35 divides n iff d divides s.

For r in {5,29}, let z be its unique Teichmuller lift, z^p=z. Mod p³ it equals r^(p²), since its reduction is r and Euler's theorem gives (r^(p²))^(p-1)=1 modulo p³. For e>=3 only terms whose denominator has valuation e,e-1,e-2 survive modulo p³; the constant term vanishes. Consequently, putting P_z(h)=sum_{1<=b<=h,p∤b} z^b/b,
    B(z) = sum_{a=1}^3 z^a/a + p P_z(3p+t) + p² P_z(3p²+pt+u) (mod p³).
This is exact for all lower digits and all e>=3, because z^p=z; it is the fixed polynomial at the actual cyclotomic root.

For transparency the second-digit computation can be reduced to h_r(j)=sum_{a=1}^j r^a/a mod p. The values B(z)/p mod p are 59+54 h_5(t) and 25+36 h_29(t), respectively. The first expression has no zero for 0<=t<71; the second has exactly t=38. At t=38, B(z_29)/p² mod p equals 24+18 h_29(u), with exactly u=64 as its zero. The arithmetic follows either by the displayed prefix formula, or by grouping terms b=kp+j and reducing modulo p or p². For example at r=29, z=231205 mod p³; the three contributions before multiplying by 1,p,p² are 115233,205555,343444 mod p³ for t=38,u=0, and their weighted sum is 120984=24p² modulo p³. Adding u terms changes B/p² by 18 h_29(u). The committed checker exhausts the 71² digit cells for each root with modular inverses and independently evaluates denominator strata at representative n. The small finite harmonic sums can also be checked using the separate Lean candidate (uncompiled).

Since no other primitive root of unity is singular, the norm valuation is exactly the evaluation valuation at this one root, with residue degree one. All remaining norms are units. Summing valuations proves the claims. For odd square n the discriminant and product P_n have the same rational squareclass (existing odd-square resultant identity). Hence odd total valuation at 71 proves nonsquareness.

## Infinite third-quarter subfamily

Fix t=38 and u=0, and choose a closed nondegenerate interval [a,b] strictly inside (3+38/p,3+38/p+1/p²). Irrationality of log_2(p) implies the rotations e log_2(p) mod 1 visit infinitely often an open interval on which [a p^e,b p^e] is contained strictly in a third dyadic quarter; shrink [a,b] first if needed. Indeed a point in (a,b) can be rotated to the middle of the quarter, and then a sufficiently small neighborhood works. The square-root interval has length (sqrt(b)-sqrt(a))p^(e/2), tending to infinity. It contains roots s=35 mod 70 with p∤s (e.g. impose s=35 mod 4970). This proves infinitely many qualifying composite squares. One may impose any further fixed compatible progression, without bounding extra prime factors or exponents.

Exact checked examples:
    s=673015, n=452949190225, e=6,t=38,u=3;
    s=240856171465, n=58011695332777480246225, e=12,t=38,u=0.
No claim of new frontier relative to all other PRs.

## Remaining obligations and verification

This resolves one full actual parity row, not the global problem. #315's cut rank, #360/#365 synchronized collision conditions and #367 character constraints still do not force a nonzero row in every degree. #323/#338/#342 explain why a fixed prime or growing restricted pool need not cover an arbitrary prescribed degree. No universal bound on common odd support, no universal exclusion of all-even rows, and no induction preserving a witness for every prescribed coprime-square inflation have been obtained. The exceptional depth cell also remains open for this local method.

Local Python 3 exact replay PASS: 10082 digit cells, 18 independent stratum evaluations, two exact hard-square examples. Committed script transcribed from executed code. No full norm computed. Lean 4.36.0 now compiles `Yamamura.Research.P71TwoRootDepth` with no `sorry`: kernel-checked root-order arithmetic, first/second/third digit residue certificates, odd total valuation, exact large hard-quarter dimensions, and replay dimensions. Harmonic-prefix congruences, denominator strata, unramified local norm valuation, cancellation layers, actual discriminant bridge, irrational-rotation family coverage, and adaptive universal rows remain unformalized. Local verification: PASS exact Python replay (10,082 digit cells, 18 independent stratum evaluations, two exact hard-square examples including n=58,011,695,332,777,480,246,225); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md; no Target/Result/graph/route/STATUS/verifier changes.

First formal goal: compile the finite digit harmonic-sum candidate; then formalize the mod-p³ denominator strata and unramified root/norm bridge. Replay:
    python3 Yamamura/Research/check_p71_two_root_depth.py
    lake exe cache get
    lake env lean Yamamura/Research/P71TwoRootDepth.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.P71TwoRootDepth` now compiles under Lean 4.36 and is kernel-checked: the exact 71-adic digit certificates — root orders (order 5 of 5, order 35 of 29), digit5 has no zero cell, digit29 vanishes exactly at t=38, and the depth-two digit vanishes exactly at u=64. Registered as graph node `p71-two-root-depth-input`. The harmonic-prefix and unramified norm bridges remain unformalized.
