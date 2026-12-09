# Complete local squareclass in 11-adic band ten for odd square degrees

Refs #1 (target/exploration), #202/#248 (band bridge), #354/#371/#372/#374 (singular and ramified methods), #355 (band-ten unit obstruction). Here p=11 and n=s² is odd with 10p^e<=n<11p^e. There is no odd square in this band for e=1. For all e>=2, including 11|s, the exact actual local criterion is
```
disc(F_n) nonsquare in Q_11  iff  3|s and b is not 4 or 6,
b = floor(n/11^(e-1))-110.
```
This is a local classification for one band, not a global proof or counterexample.

## The cubic pair and complementary normalized sign

Put A=11^e F_n, a=v_11(n), P=11^a and d=n/P. The roots of G_n consist of eta*xi with eta^d=xi^P=1, except 1. For a>0, necessarily a<=e-1: at a=e the mantissa would be the odd square d in [10,11), impossible. For a=0 the inequality also holds. The first two denominator layers are unchanged by the wild factor, so A(eta*xi) agrees with A(eta) mod p² in valuation (remaining terms have valuation at least two).

The monic harmonic U_10 factors into root orders 1,3,60,6,60; only the primitive cube pair and the identity can be singular for odd square d. The identity is omitted entirely when a=0. If eta has order three, put t=eta^(11^e), so u=eta^(11^(e-1))=t^(-1). The first two normalized layers at eta give
`A(eta)/11 mod 11 = H_10(t)/11 + t H_b(t^(-1))`,
where H_k(X)=sum_{j=1}^k X^j/j. Here H_10(t) has coefficients divisible by 11 in Z_11[t]/(t²+t+1). The complete blocks in the second layer vanish modulo 11 because H_10(u)=0, and the incomplete block has multiplier t^10=t. In order b=0..10 the norm residues are
`10,2,2,2,4,10,9,7,6,2,10`.
None is zero, so the primitive cube orbit has total valuation 2P and unit character negative exactly when b is not 4 or 6.

Write Q=U_10/Phi_3. If 3|s, the complementary product on the tame roots outside the cube pair and 1 has residue character that of
`Res(Q,G_d) / N(Q(t))`.
Indeed the additional Phi_3 product is the norm of (G_d/Phi_3)(t)=d/3 and is a square. The removed leading scalar 1/10 is raised to d-3, even, and the X-factor product is 1. Each remaining tame root is repeated P times in the full product, with P odd, and the p^e-th powers preserve the character. Evaluate the finite field period at all 100 odd s0 modulo 660 with 3|s0 and 11∤s0, where d=s0²: all complementary signs are positive (residues 1,3,4,5,9). If 3∤s, all 200 applicable nonsingular tame cases of the full Res(U_10,G_d) have positive sign. The determinant checker performs these finite evaluations independently of the harmonic lift table.

## Ramified identity: finite depth and no variation

Suppose a>0 and put l=e-a. Because d is an odd square in [10*11^l,11^(l+1)), l>=2. If l=2, the only d is 1225, with b=1 and identity valuation one. If l=3, the only d are 13689 and 14161, with (b,c)=(3,1),(7,0), identity valuation two; here c is the next digit. These valuations hold at the actual e because e>=a+l>=l+2.

For l>=4 the following exact prefix tree gives v=v_11(A(1))<=4. For precision 11^K, K<=5, enumerate the K-digit base-11 prefix z of n starting at the leading band digit (use 'a' for digit ten). Since e>=6, the constant p^e contributes zero. Splitting the harmonic sum into denominator layers gives
```
A(1) = sum_{j=0}^{K-1} 11^j S(floor(z/11^(K-1-j)), 11^(K-j)) mod 11^K,
S(L,M) = sum_{1<=i<=L,11∤i} 1/i mod M.
```
Every complete M-period in S vanishes by pairing i with M-i, so checking prefixes is cheap, without computing a polynomial of degree n. The zero prefixes at each precision are exactly
```
K=1: a
K=2: a0, a3, a7, aa
K=3: a74, a76
K=4: a744, a746
K=5: none
```
Thus in all cases v<=l+1. On pure wild roots the terms with exponent divisible by P are constant; each remaining term has exponent denominator scale at least 11^(l+1), and multiplication by xi^i-1 strictly raises its valuation. Hence A(xi)-A(1) has valuation >l+1. All P-1 nonidentity roots in this fiber have the same valuation and leading unit, so their normalized contribution has even valuation and square unit. No high-shell cancellation argument or guessed valuation is needed.

Putting fibers together gives exactly
`v_11(disc(F_n)) = a + (P-1)v + 2P*[3|s] - e(n-1)`,
where the identity term is zero by definition when a=0. It is always even. The extracted integer factor n/11^a is square and the sign positive. The discriminant's unit character is therefore just the cubic digit sign when 3|s, and positive otherwise.

## Controls and status

Hard degrees 13689 (unramified) and 1656369 (ramified) give nonsquare units; hard degree 202293729 is a ramified square at 11. The exact deep hard degree 490493253069495225=700352235² has a=8,e=16, prefix a746 at precision 11^4, and A(1)≡102487=7*11^4 mod 11^5. Its identity depth four contributes even valuation; the cube digit b=7 gives a nonsquare unit.

`node Yamamura/Research/check_eleven_tenth_singular.js` passed hosted V8 replay: 300 complementary determinant rows, all 11 cube lift digits against unblocked sums, 100 identity prefix comparisons against unreduced reciprocal sums, and exact hard controls. Lean 4.36.0 now contains `Yamamura.Research.ElevenTenthSingular`: kernel-reduced exact cubic-residue quadratic-character table, deep hard-degree band and dyadic-quarter positions, the depth-four certificate `102487=7*11^4`, and numerical prefix-tree controls. The finite prefix tree proof, exact complementary determinant signs, finite-field resultant bridge, and actual norm assembly remain unformalized. Local verification: PASS hosted V8 replay (300 complementary determinant rows, all 11 cube lift digits, 100 identity prefix comparisons, exact hard controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: the depth-four prefix certificate and the exact complementary determinant signs, then the actual norm assembly. No Target/Result/graph/route changes. Adaptive pointwise witness selection remains open.

## Lean verification status

`Yamamura.Research.ElevenTenthSingular` now compiles under Lean 4.36 and is kernel-checked: cubic-pair unit residues are nonzero and their quadratic characters are positive exactly at digits 4,6 (`cubic_residue_characters`), plus exact deep hard-degree controls and the depth-four identity-prefix certificate. Registered as graph node `eleven-tenth-singular-input`. The prefix tree, complementary determinant rows, and actual norm assembly remain unformalized.
