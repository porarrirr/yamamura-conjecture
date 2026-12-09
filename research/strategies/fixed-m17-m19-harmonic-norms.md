# Fixed multipliers 17 and 19: explicit residual obstruction

Related #1, #54, #95, #98. Mathematical research, exploration, target node. Candidate, not Lean-verified.

**Correction:** the full F_19 norm is not the norm needed for the fixed-multiplier theorem. An earlier scope comment and branch commit used the wrong constant term. The full F_19 resultant is independently prime (certificate in the replay), but cannot eliminate the harmonic-norm exceptions. No complete 19q theorem is claimed.

## Claim

For m=17 or 19, for every prime q<=10^8, disc(F_(mq)) is nonsquare. More generally, every prime q not dividing C_m (defined below) is covered. The published alternating-group containment then gives S_(mq). The two residual cofactors are composite; their factors are not known here.

Write H_m=F_m-1, L=lcm(1,...,m), G_m=(X^m-1)/(X-1), P_m=Res(G_m,L H_m), Y_m=L H_m(1). Exact determinants give:

- m=17: Y=37*1138979; P=647*17443*C17, where C17=3291855217788766371403458060280556940111412747926432915710440592268574534806293525363272708840687106737151.
- m=19: Y=3*37*7440427; P=93788553883*C19, where C19=5942761558389119099738222614496341082845168296500575080811434287831046452970329140954284139920116733022395610793688507947842275746156709289.

All explicitly factored primes are certified by trial division. Both residuals fail Fermat base 2. Exhaustively sieve all 5,761,455 primes <=10^8, none dividing either residual.

For q>m, q F_(mq) reduces modulo q to H_m(X)^q, not F_m(X)^q. Also G_(mq) reduces to G_m^q (X-1)^(q-1). Thus if q does not divide P_m Y_m the normalized resultant is a q-unit. For odd mq, the discriminant formula disc(F_n)=(-1)^(n(n-1)/2) n Res(G_n,F_n) shows odd q-valuation (1-(n-1)), ruling out a square. The same unit argument works for any odd exponent a in n=m q^a with q>m and q coprime to P_m Y_m. For n not 1 mod 4 use the published Proposition 1.

## Local exceptions

For odd n=1 mod 4, prime p not dividing n, e=floor(log_p n), b=floor(n/p^e), p^e F_n reduces to H_b(X)^(p^e). Its resultant with G_n is Res(G_n,H_b)^(p^e). Since n-1 and the exponent of the leading coefficient of H_b in the resultant are even, disc(F_n) is locally nonsquare whenever n Res(H_b/LC(H_b), G_n mod H_b) is a nonzero quadratic nonresidue mod p. Compute the geometric sum modulo H_b by binary doubling. This avoids constructing the degree-n polynomial.

Exact witnesses (m,q,p,b,normalized residue):
(17,5,13,6,5), (17,13,19,11,10), (17,17,7,5,5), (17,37,7,1,6);
(19,3,5,2,2), (19,7,5,1,3), (19,11,7,4,5), (19,19,29,12,26), (19,7440427,5,2,3), (19,93788553883,5,2,2).
These cover all small q in the hard congruence class and all eligible explicitly factored primes. Other explicitly factored primes are covered by Proposition 1.

## Verification and handoff

Python 3.13.5, SymPy 1.14.0: separate local runs independently computed harmonic resultants, the ten local residues, exact factorization products, base-2 compositeness and the sieve (4.69s). Also independently checked the unrelated full F19 resultant's 32-node certificate, Bareiss determinant, and six local residues with five full resultant controls. The consolidated repository script was assembled from these tested components but has not been executed as a single file in the checkout. Lean/cache/tests/verifier not run, executable unavailable.

Replay: `python3 Yamamura/Research/check_nineteen_times_prime.py`. First mathematical goal: factor C17 and C19 or show a uniform nonsquare witness for all eligible prime divisors (q=1 mod 4 for m=17, q=3 mod 4 for m=19). First formal goal: the normalized harmonic reduction, then the determinant and local nonresidue certificates; link #54. Standard commands: `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. No target or proof graph edit. Not a solution of the global conjecture.
