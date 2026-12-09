# Penultimate-band reciprocal singularity obstruction

Refs #1, #2, #46, #53; target/exploration, mathematical research candidate; reciprocal exclusion core is Lean verified, while coefficient reversal/Frobenius/resultant connections are not. No route or graph changes.

## Exact claim

Let p be an odd prime >=5, n=1 mod 4 positive, n=p^a d with p not dividing d, and e>=0 such that (p-2)p^e <= n < (p-1)p^e. Write H_m(X)=sum_{j=1}^m X^j/j over F_p, G_d=(X^d-1)/(X-1), and A=p^e F_n. If a power p^j is -1 modulo d (or d=1), then Res(G_d,H_(p-2)) is nonzero. In fact for any nonidentity odd-order root alpha of H_(p-2), alpha^-1 is not a root. Thus singular orders r|d must have -1 outside <p> in (Z/rZ)^*, and the singular gcd has degree at most (d-1)/2. No hypothesis on e relative to a is required.

Proof: let L=H_(p-1). The coefficient reversal j -> p-j gives L(X)+X^p L(1/X)=0. Since H_(p-2)=L+X^(p-1), we obtain
H_(p-2)(X)+X^p H_(p-2)(1/X)=X^(p-1)+X.
At an odd-order alpha, both summands on the left cannot be zero, because alpha^(p-2)=-1 is impossible in an odd-order group in odd characteristic. If alpha is a common root with G_d and p^j=-1 modulo its order, Frobenius would give H(alpha^-1)=H(alpha)^(p^j)=0, a contradiction. Inversion injects the set of common roots into its disjoint complement in the d-1 nonidentity d-th roots; G_d is squarefree because p does not divide d.

An explicit equivalent condition for r>1 odd: factor r into prime powers ell^b. Then -1 is in <p> mod r iff all v2(ord_(ell^b)(p)) equal the same strictly positive integer. Indeed in each cyclic prime-power unit group the exponent j must be half the order modulo the order; the resulting congruences are simultaneously solvable iff the 2-adic valuations agree and are positive. For sufficiency, write orders 2^u o_i with o_i odd and take j=2^(u-1) lcm(o_i). Necessity follows by taking v2(j). In particular any singular root of prime-power order has odd Frobenius degree.

## Exact local consequence

H_(p-2)(1)=1, since H_(p-1)(1)=0. For e>=1, reduction of A modulo p is H_(p-2)(X)^(p^e), because only k=j p^e survive and their coefficients reduce to 1/j. The formula below is not asserted for e=0, when the constant 1 survives. G_n mod p=(X-1)^(p^a-1) G_d^(p^a). Hence Res(G_n,A) mod p equals Res(G_d,H_(p-2))^(p^a), nonzero under the hypothesis (or whenever the finite resultant is nonzero). The discriminant identity for n=1 mod 4 is D=n p^(-e(n-1)) Res(G_n,A). Consequently v_p(D)=a-e(n-1) and the normalized unit mod p is d Res(G_d,H_(p-2)), since Frobenius fixes F_p. The local square class is thus decided by the parity of a and the Legendre symbol of that unit. The discriminant consequence is restricted to e>=1; the inverse obstruction itself is independent of e.

For odd d, put B=H_(p-2)/X. Then Res(G_d,H)=Res(B,G_d)=Res(B,X^d-1)/Res(B,X-1), since G_d(0)=1 and d-1 is even. B(1)=1 ensures the denominator is nonzero. Compute X^d mod B by binary exponentiation, and correct for the leading coefficient when taking the resultant of the remainder. This is an exact finite-field algorithm logarithmic in d in polynomial multiplications.

For any odd square d with p not dividing d, d itself in the leading band p-2, or d in that band at some positive e, multiplying d by p^(2k) keeps the band and finite resultant unchanged, so a nonresidue seed gives all such positive-exponent square towers. Example p=7, d=289, n=289*7^(2k), k>=0, e=2+2k: finite unit is a nonresidue. This is a sufficient pointwise family, not claimed new relative to all other local witnesses.

## Replay and limitations

Run `python3 Yamamura/Research/penultimate_band.py` (Python 3.13.5, SymPy required). On odd roots s=3..2001 and primes 5<=p<60, restricting to e>=1 and leading digit p-2, 392 pairs: 162 satisfy inversion (including d=1), all nonsingular; 10 singular pairs outside the sufficient condition; 119 nonresidue witnesses in total including 48 under inversion. Independent SymPy polynomial resultants agree in 173 p-free odd-d cases 1<=d<=41, 5<=p<32. Also 14 full reduced resultants Res(G_n,A mod p) for n<=150 and 5<=p<20 agree, including one ramified case. For the seed p=7,d=289 the resultant is 6 and normalized unit is 5 mod 7. These test finite resultants, not the global discriminant independently. The inversion condition is sufficient, not necessary. No global pointwise coverage. The algebraic core excluding simultaneous vanishing after coefficient reversal is kernel-checked in `Yamamura.Research.PenultimateBand`. First remaining formal obligation: coefficient reversal identity in characteristic p, then Frobenius exclusion and resultant connection (#54). Lean/harness not run; no local lean/lake executables. Next: lake exe cache get; lake env lean Yamamura/Research/PenultimateBand.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.
