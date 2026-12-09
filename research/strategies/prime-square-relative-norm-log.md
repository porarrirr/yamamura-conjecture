# The Wolstenholme defect between the actual prime-square cyclotomic norms

Refs #1 (target/exploration), #231/#253 (support/projection), #301/#305/#307/#308 (prime-square cuts, actual rank, and q-adic normalizations). This is a depth-seven comparison, not an odd-valuation witness for a hard degree.

Let q>=7 be prime, n=q², B(X)=q²F_n(X), U=Res(Phi_q,B), V=Res(Phi_(q²),B). These are rational q-adic units in 1+q Z_q. Let H=sum_{j=1}^{q-1}1/j, eta have order q, L(eta)=sum_{j=1}^{q-1}eta^j/j, and T_j=Tr_{Q_q(eta)/Q_q}(L(eta)^j). The exact congruence is
```
V / U^q ≡ 1 - 2 q^3 H + (q^4/3) T_3 - (q^5/4) T_4  (mod q^7).
```
In particular V≡U^q mod q^6 iff H≡0 mod q^3, the Wolstenholme-prime condition. The quotient is unchanged if B is replaced by lcm(1,...,q²) F_n: the scalar powers in V and U^q coincide.

## Relative projection before taking the logarithm

Put W(X)=sum_{1<=j<q²,q∤j} X^j/j and C=1+q². At xi of order q² with eta=xi^q,
`B(xi)=C+q L(eta)+q² W(xi)`.
Write each exponent as qt+r, 1<=r<q. Modulo q, the coefficient 1/(qt+r) is independent of t, so W(xi) is divisible by q in the integral cyclotomic ring: its reduction contains sum_{t=0}^{q-1}eta^t=0. The relative trace of W is exactly zero, since none of its exponents is a multiple of q. Moreover the absolute trace of the entire integral ring at order q² lies in q Z_q (check monomials: trace 0, -q, or q(q-1)). Therefore
`log V ≡ q log N_q(C+q L) (mod q^7)`.
Indeed in the correction log(1+q² W/(C+qL)), the linear trace is zero and the trace of every term of index j>=2 has valuation at least 3j-v_q(j)+1>=7. In particular V≡N_q(C+qL)^q mod q^7. The assertions about the traced integral expressions also follow directly in Z_q[xi], since C+qL is 1 modulo q and invertible by its convergent geometric series there.

At eta of order q, B(eta)=C+qH+q²W(eta). Here W(eta) is divisible by q by grouping the q terms for each residue. Its trace is -S, where S=sum_{1<=k<q²,q∤k}1/k. Reflecting k→q²-k gives
`2 S ≡ -q² sum k^(-2) (mod q^4)`.
The inverse-square sum is zero modulo q² because multiplication by 2 permutes the units modulo q² and 1-2^(-2) is a unit. Hence S≡0 mod q^4. In the logarithmic correction for U the linear term is consequently 0 mod q^6 and all higher terms start at q^6. Thus
`log U ≡ (q-1) log(C+qH) (mod q^6)`,
or U≡(C+qH)^(q-1) mod q^6.

## Traces and subtraction

Reflection modulo q² and the analogous inverse-square sum modulo q prove q²|H (classical Wolstenholme congruence; see [Conrad's notes](https://kconrad.math.uconn.edu/blurbs/gradnumthy/padicharmonicsum.pdf)). For powers of L the trace is q times the cyclic constant coefficient minus H^j. Hence T_1=-H, and
`T_2 = q sum_{i+j=q} 1/(ij) - H² = 2H-H²`.
For odd j the cyclic constant term vanishes mod q by reflecting every r→q-r, so q²|T_j for odd j; for every positive j one at least has q|T_j. Expanding around C gives
```
log N_q(C+qL) ≡ (q-1) log C - qH + q^3 H - q² H
                       + (q³/3) T_3 - (q⁴/4) T_4    (mod q^6),
log U ≡ (q-1)(log C + qH - q³ H)                     (mod q^6).
```
For the first line j>=5 contributes nothing at this precision: j=5 is odd, and for j>=6 the extra trace divisibility is enough, including indices divisible by q. The second line uses qH=0 mod q³. Taking q times the difference gives the displayed defect; the q^5 H term vanishes mod q^7. Exponentiating changes nothing at this precision since the difference starts at valuation 5. In particular the trace terms vanish mod q^6, and 2 is a unit, proving the equivalence with H≡0 mod q³.

## Verification boundary

`node Yamamura/Research/check_prime_square_relative_norm_log.js` computes full modular multiplication determinants in the two cyclotomic quotient rings, and also the intermediate norm, for q=7,11,13,17,19 modulo q^7. Independent cyclic coefficient traces and exact inverses reproduce the congruence in every row; the code separately checks H≡0 mod 16843³, not a determinant at that large prime. Hosted V8 replay passed, and local Node replay passed. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareRelativeNormLog`: kernel-reduced harmonic depth-two certificates, normalized nonzero harmonic digits, relative fifth-digit rows, and the Wolstenholme-prime control modulus comparison. Relative trace vanishing, absolute q-divisibility on monomials, cyclotomic multiplication determinants, and the truncated norm/log identities remain unformalized. Repository unit tests passed (8 tests); `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit).

First formal obligation: relative trace vanishing and absolute q-divisibility on monomials, followed by the truncated norm/log identities. Then `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. Since q is odd and q²F_n lies in the first q-adic band, the ratio is already a local square at q. The congruence detects a harmonic invariant, not a failure of local squareness. The universal hard-prime-square gap remains to force an odd nonlifting valuation or another actual local witness. No Target, Result, proof graph, route or verifier changes.

## Lean trace input

`Yamamura.Research.WolstenholmeTraceInput` kernel-checks the first formal goal inputs: Frobenius additivity of power-sum traces in characteristic `p` (`(∑xᵢ)^p = ∑xᵢ^p`), complete-period monomial trace vanishing for nontrivial `q`th roots of unity, the Wolstenholme harmonic pairing `1/j + 1/(q−j) = q·(j(q−j))⁻¹` (the q-divisibility input), and the depth factorizations `q⁷ = q³·q⁴` etc. The relative trace projection assembly, truncated q-adic log expansion of the actual norm ratio, and the depth-seven norm identity itself remain unformalized.
