# Singular last-band 59-adic witnesses for odd square degrees

Refs #1 (target, exploration), #2, #9, #11, #17, #23. Primary role: mathematical research. Candidate proof; Lean not run. Concurrent last-band p=11 scope is distinct: this note treats eight double roots of H_58 over F_59 and their collective first-order norm. No target, graph or active-route changes.

## Statement
Let p=59, L=p^8-1, n=s² with s positive odd, p∤s and gcd(s,L)=29. Suppose q=p^e, e≥2, 58q≤n<59q. Set r=floor(n/p^(e-1))-58p (0≤r≤58).
Define
 A_r = product over a in {4,5,12,15,16,21,45,48} of (b_a+sum_{j=1}^r a^j/j) in F_59,
with b_a respectively 33,38,56,40,32,23,6,47.
If A_r≠0 then v_p(disc(F_n))=8-e(n-1), and the character of the normalized unit equals chi_p(A_r). Thus the discriminant is a nonsquare for r in
 {6,7,8,10,13,15,19,20,25,28,30,32,33,38,40,41,42,45,46,49,51,53,55}.
For r in {4,9,21,35,43}, first-order lifting is inconclusive, not a square claim. For the other 31 digits the local discriminant is a square. There are infinitely many degrees satisfying the nonsquare criterion within the unresolved third dyadic quarter. This is not a universal result.

## 1. Uniform reciprocal complement identity

Write G_n=1+X+...+X^(n-1) and H=H_(p-1)=sum_{j=1}^{p-1} X^j/j over F_p. The identity X^p H(1/X)=-H(X) follows by replacing j by p-j. Also H(1)=0 by pairing j with p-j. Consequently H=X(X-1)Q with Q reciprocal of even degree p-3: reverse H/X, which is anti-reciprocal of odd degree p-2, and divide by X-1. (No assumption on simple roots of H.)

For any monic squarefree reciprocal E of even degree with no roots ±1 and constant term 1, Res(E,Q) is a square in F_p: write Q(X)=X^k T(X+X^(-1)) using the recurrence for X^j+X^(-j), where k=(p-3)/2. Pair the roots beta of E with beta^(-1); the product of the T-values, once per pair, is Frobenius invariant, and the factors beta^k multiply to 1. Therefore Res(E,H)=E(1) times a square (Res(E,X)=1 and Res(E,X-1)=E(1)). This permits repeated roots of H. In particular if p∤n and Res(G_n,H)≠0, the normalized discriminant for any n=1 mod4 in the last band has local square class n*n, so that nonsingular last-band unit testing cannot succeed. Singular lifting is essential.

## 2. Identify exactly the singular roots

Factor H_58 over F_59: the multiset of (degree,multiplicity) is two (1,1), twelve (1,2), four (2,1), three (8,1). Hence every nonzero root has order dividing L. Here v_29(L)=1, so gcd(n,L)=29. The exact finite polynomial gcd gcd(H,X^29-1) equals (X-1)D, where D=product(X-a) over the eight listed a. These are distinct and closed under inversion, and each has order 29. As p∤n, G_n is squarefree, excludes 1, and gcd(G_n,H)=D. The finite identities are checked by the replay (factorization and separate gcd); they are formalization obligations, not presumed formal results.

Let E=G_n/D in F_p[X]. E is monic, squarefree, reciprocal, even degree, constant 1, and no ±1 roots. D(1)=49 mod59. Thus E(1)=n/49 is a nonzero square. Section 1 implies Res(E,H) is a nonzero square. Notice that multiplicity two of the eight roots in H does NOT make their multiplicity two in the resultant indexed by G_n; G_n has each once.

## 3. Exact stationary root lift to precision p²

Let z be the Teichmüller lift of a listed root (order 29 in Q_p, z^p=z). Its reduction mod p² is a^p mod p²: Fermat and the binomial theorem give (a^p)^p=a^p mod p². Since 29|n, z is a root of G_n. Set A=q F_n. Reduction of A is H^q, hence A is p-integral. Mod p² only terms with v_p(k)≥e-1 survive; the constant q vanishes because e≥2. Terms k=i q (1≤i≤58) give H_58(z) with rational p-integral coefficients. Terms k=j q/p, p∤j, 1≤j≤58p+r give p z^j/j, since z^p=z. Split j into complete p-blocks and a final partial block. Each full block is a power of z times H_58(a)=0 mod p. The final block begins at 58p, and a^(58p)=1. Consequently
 A(z)/p = H_58(z)/p + sum_{j=1}^r a^j/j (mod p).
The eight constants b_a are computed by summing a Teichmüller representative to precision p²; H_58(z) is divisible by p. No lifting of a root of H is assumed.

All remaining roots of G_n reduce to roots of E (p∤n, unramified splitting), so their A-values are units and their product reduces to Res(E,H)^q, a nonzero square by section 2. If all eight displayed scalar residues are nonzero, each A(z) has valuation 1. Thus v_p(Res(G_n,A))=8 and its normalized unit has character chi_p(A_r). The published discriminant identity, also immediate from F'_n=G_n and lc(F_n)=1/n, is disc(F_n)=n q^(-(n-1)) Res(G_n,A) for n=1 mod4. Its prefactor is a rational square for n=s². This gives the claimed exact valuation and character, with no inference from singular zero residues.

## 4. Infinite families in the unresolved dyadic quarter

Use r=6. For each e≥2 the corresponding interval for n is
 [(58p+6)p^(e-1),(58p+7)p^(e-1)).
The interval of square roots has length tending to infinity. In particular for all large e there is an s=29 mod 2pL within it; this ensures odd s, p∤s and gcd(s,L)=29. The interval ratio is 3429/3428. By irrationality of log_2(59) (unique prime factorization), infinitely many e have the lower endpoint lying between (25/16)Q and (13/8)Q for a power Q of 2, by the density of irrational rotations. The entire interval then lies inside [3Q/2,7Q/4), the third dyadic quarter where the criterion #9 is inconclusive for squares. Thus these genuinely singular 59-adic witnesses cover infinitely many hard dyadic degrees. For example s=709460959 (e=9) and s=5449472447 (e=10) give n=503334852345199681 and n=29696749950612167809, with residues (3,36,52,43,46,54,44,40) for both. Neither example is a global counterexample.

## 5. Reproduction, controls and limits

Run python3 Yamamura/Research/last_band_59.py (Python 3.13.5, SymPy 1.14.0). Exact replay: all 59 digits, 472 direct surviving-coefficient root values, six independent polynomial gcd and complementary resultant checks across square, nonsquare and zero controls, and two additional dyadic-unresolved examples. It computes E mod H by binary geometric sum modulo D*H followed by exact division by D, avoiding division by zero at a common root. It computes first-order root values directly from all surviving coefficients, independently of the full-block cancellation. 11.92 s, 129912 KiB peak RSS. An initial run attempting 59 full complementary checks timed out at 30 s; the reported replay uses six such checks and retains all 59 direct digit checks. No full rational discriminant or degree-n matrix was evaluated for these large n.

Lean/lake/elan absent; git ls-remote failed DNS. Lean v4.36.0, cache, repository tests and verifier NOT RUN. LastBand59.lean is an uncompiled finite-arithmetic candidate with kernel decide, not a verified declaration. First unresolved Lean goal: check the eight base residues and digit table; next formalize the finite gcd and splitting bound, reciprocal complement, and the stationary root evaluation. Next commands:
 lake exe cache get
 lake env lean Yamamura/Research/LastBand59.lean
 python3 Yamamura/Research/last_band_59.py
 python3 -m unittest discover -s tests
 python3 scripts/verify.py
No universal coverage; five singular digits remain undetermined and most square degrees fail the hypotheses. A general method for choosing a suitable degree-dependent prime or proving global nonsquareness remains the central obstacle.
