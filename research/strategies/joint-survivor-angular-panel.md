# A correlated third witness on the recurring Q3 windows

References: #1, #606, #633. This is an exploratory result outside the selected route.

**Claim.** There are arbitrarily large fixed-relative-width intervals wholly inside third dyadic quartiles on which the limiting fraction of prime-square degrees certified by \(\{7,11,13\}\) is \(1133/1296\). Exactly half of the degrees that pass both older local square tests fail at 13 in the limit. No statement is made for every Q3 block, and \(163/1296\) survive all three tests on these intervals.

## The local linkage

For odd square \(n=q^2\) let \(A_n(X)=(X^n-1)/(X-1)=F'_n(X)\). Fix an odd \(p\nmid n\), put \(e=\lfloor\log_p n\rfloor\), \(b=\lfloor n/p^e\rfloor\), and \(H_b(X)=\sum_{i=1}^bX^i/i\bmod p\). The reduction of \(p^eF_n\) is \(H_b(X^{p^e})\). Since \(A_n\) is monic and separable mod \(p\), Frobenius permutes its roots. The normalized product of \(p^eF_n\) at the roots therefore reduces to the product of \(H_b\) at those same roots. With \(Q=bH_b/X\), this equals \(b^{1-n}\operatorname{Res}(Q,A_n)\): the product of the roots of \(A_n\) is 1 and the resultant swap has even sign. The discriminant is \(n\prod_{\zeta\ne1,\ \zeta^n=1} F_n(\zeta)\), with positive sign because \(n\equiv1\bmod4\). If the reduced product is nonzero, its Legendre sign is the whole local square test, since \(n\) is a rational square and the valuation \(-e(n-1)\) is even.

For \((p,b)=(7,5),(11,9),(13,5)\) the program checks that \(X-1\) is invertible modulo \(Q\) and \(X^T=1\bmod Q\) for \(T=2400,885780,28560\), respectively. Each \(T\) is divisible by \(p-1\), so the power of \(b\) respects the same period. For \(\gcd(q,T)=1\), no root of \(Q\) can satisfy \(X^{q^2}=1\), because such a root has order dividing both \(T\) and \(q^2\) but is not 1. Thus all these residues are nonsingular. The program compares FLINT resultants and independent multiplication determinants for all distinct square exponents: 40, 2916 and 96.

## The exact joint calculation

The common period is \(L=602330400\), with \(\varphi(L)=119439360\). The compatibility keys for the three periods are 240, 420 and 1680 (the gcd of each period with the lcm of the other two). For each reduced \(r\bmod1680\), use the keys \(r\bmod240,r\bmod420,r\bmod1680\) for the three signs. Any three lifts in these fibres agree modulo every pairwise gcd and therefore yield exactly one class modulo \(L\). The fibre sizes are 10, 1944 and 16 respectively.

The sign at 13 is **not** balanced in each fibre: its negative count is 6, 8 or 12 out of 16, occurring in 128, 192 and 64 keys. Nevertheless the exact weighted join has 14,837,760 classes per sign pattern with 11-negative and 15,022,080 per sign pattern with 11-positive, hence exactly 15,022,080 old survivors are excluded at 13 and exactly as many remain. This was counted rather than assuming independence. Two explicit strict-Q3 degree controls with 99-digit odd roots are checked in the script: one is 7/11-positive and 13-negative, and the other survives all three. These controls do not require root primality.

## Recurrence and density transfer

Every degree in \([12600,12900]\) lies strictly inside each of \([5\cdot7^4,6\cdot7^4)\), \([9\cdot11^3,10\cdot11^3)\), \([5\cdot13^3,6\cdot13^3)\), and \([3\cdot2^{12},7\cdot2^{11})\). By simultaneous pigeonhole approximation on the three-torus, there are unbounded integers \(j>0\) such that \(j(\log_7 11,\log_{13}11,\log_2 11)\) is arbitrarily close to an integer vector. Indeed, differences of two points in the same cell of ever finer cubic grids give such \(j\); bounded \(j\) would force \(\log_7 11\) to be rational. Thus \([12600,12900]11^j\) remains inside all four translated bands along an infinite subsequence. The square-root windows have fixed positive relative width. The [fixed-modulus prime number theorem in arithmetic progressions](https://dlmf.nist.gov/27.11#E13) gives each reduced class mod \(L\) equal limiting weight in those windows; subtract the endpoint asymptotics and note that primes dividing \(L\) are eventually outside the windows. The proportion is \(1-15022080/119439360=1133/1296\).

Lean verifies the weighted table, survivor split, exact ratio and seed-band inequalities. Determinants and the input histogram are independently replayable in Python; the resultant linkage and analytic density transfer are written proofs, not Lean declarations. Replay:

    python3 Yamamura/Research/check_joint_survivor_angular_panel.py
    python3 scripts/verify.py

The next obligation is not another unconditional density calculation. Force a moving witness on the explicit all-positive classes, or obtain a contradiction from their simultaneous local-square conditions. The positive classes here have positive limiting density, not just a finite numerical fluctuation.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.JointSurvivorAngularPanel` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.JointSurvivorAngularPanel` compiles under Lean 4.36 and is kernel-checked: the joint signed table, survivor splitting, exact coverage fraction `1133/1296`, and seed-interval arithmetic behind the three-prime weighted CRT join. Registered as graph node `joint-survivor-angular-panel-input`. The local linkage and PNT transfer remain unformalized.
