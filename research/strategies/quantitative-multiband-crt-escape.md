# Quantitative CRT escape from simultaneous low-band witnesses

Refs #1 (node target, exploration), #5/#8/#87/#163 (fixed-prime escapes), #151/#202 (actual discriminant bridge), #227 (dyadic square class), #228/#278 (exceptional sets), #265/#276 (generic conductor obstructions), and #289–#291 (concurrent work). Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544290382. Primary role: mathematical research, with a scoped refutation of a restricted witness strategy. No change to Target, Result, graph, route, toolchain or verification files.

**Status:** unconditional elementary prose proof candidate, not kernel checked. The quantitative result is for the actual truncated logarithm, not an artificial substitute for its quadratic character. It does not prove universal witness existence or refute Yamamura.

**Concurrent review (through #296):** #294 independently proves the same two-scale obstruction, with stronger explicit constant 8 and a more general factor-degree formulation; #296 independently checks it. Credit both. The present contribution is an independent stdlib Python replay (full exponents, 641 seed checks, no floating point), an explicit elementary proof, and the PNT asymptotic constant 7/3 for this construction, not a novelty claim for the shared theorem. #292/#293 extend ramified inflation families and #295 audits nonsquare-degree analytic interfaces. None eliminates isolated hard-square exceptions.

## 1. Exact simultaneous congruence lemma

Write F_n=1+sum_(i=1)^n X^i/i, Q_n=F_n', and D_n=disc(F_n). Let n=s²>1 with s odd. For an odd prime p<=n, write e=floor(log_p n), q=p^e, m=floor(n/q), so e>=1 and 1<=m<=p-1. In F_p[X] set

    H_m(X)=m sum_(i=1)^m X^(i-1)/i.

This is monic of degree m-1 with nonzero constant coefficient. For an integer b>=m define

    T(p,b)=lcm_{1<=j<=min(b-1,p-2)}(p^j-1),

with the empty lcm equal to 1.

**Lemma.** If n=1 mod p*T(p,b), then D_n is a nonzero square in Q_p. No separability hypothesis on H_m is needed.

Proof. For m=1 the monic resultant below equals 1. Otherwise every root alpha of H_m is nonzero and has degree j<=m-1 over F_p, hence alpha^(p^j-1)=1. Thus every such alpha is a root of X^T-1, where T=T(p,b). Write n-1=p*T*k. In characteristic p,

    Q_n-1 = X (X^(n-1)-1)/(X-1)
          = X (X^(T*k)-1)^p/(X-1).

Every root of H_m other than 1 has multiplicity at least p on the right, and the root 1 has multiplicity at least p-1 after the division. These bounds exceed deg(H_m)<=p-2, so H_m divides Q_n-1, including repeated roots. Consequently Res(H_m,Q_n)=1, by the monic multiplication determinant. This gives a sufficient period for the original polynomial, not merely a relation between signs.

For the local discriminant bridge, B=q F_n is in Z_p[X], and

    B mod p = (X H_m / m)^q.

Indeed the only terms of valuation zero are indexed by iq, 1<=i<=m, and Frobenius fixes F_p. Since Q_n is monic and Q_n(0)=1,

    Res(Q_n,B) mod p = (1/m)^(q*(n-1)) Res(H_m,Q_n)^q
                     = (1/m)^(n-1).

The resultant orientations have no sign discrepancy since n-1 is even. This residue is a nonzero square. In the exact identity

    D_n = n q^(-(n-1)) Res(Q_n,B)

the sign is positive because n is an odd square (n=1 mod 8), and the external factor n q^(-(n-1)) is a rational square. Hensel's lemma makes the remaining unit a square in Q_p. This proves the lemma, including m=p-1 and p=3. Compare the compression in #202 and the square-degree bridge in #228/#278. In particular our hypotheses imply p does not divide n; #151's stated Band-2 nonsquare theorem explicitly assumes that, while the normalized resultant argument itself is valid even without that restriction for square n.

## 2. Effective height bound in the hard quarter

For integers y>=3,b>=1 define

    M(y,b)=lcm(2, {p, p^j-1 : odd primes p<=y,
                               1<=j<=min(b-1,p-2)}),

where p is included even if the range of j is empty. For every even positive multiple M of M(y,b), there is a hard-quarter odd square n=s² with s=1 mod M and

    n < (43 M)^2.

To see this, take h minimal with 2^h>=16M. Then 2^h<32M. The interval

    [sqrt(3/2)*2^h, sqrt(7/4)*2^h)

has length greater than M: sqrt(7/4)-sqrt(3/2)>1/16. It therefore contains an integer s congruent to 1 modulo M. As M is even, s is odd. Squaring gives exactly the hard third quarter with dyadic index 2h, and s<43M. For every odd p<=y we have p|M, hence p<n and n=1 mod p*T(p,b). Section 1 proves D_n locally square at every such p whose actual leading digit is <=b. For p=2 use the mod-8 resultant congruence of #227: in quarter 6 the normalized resultant is 1 mod 8, and the discriminant prefactor is a square. Thus D_n is square in Q_2 as well. This use of #227 is a mathematical dependency on its reported checked congruence, not a new Lean link.

For a simple explicit height estimate put theta(y)=sum_(p<=y) log p. Then

    log M(y,b) <= log 2 + (1+b(b-1)/2) theta(y).

Also theta(y)<=4 y log 2: for dyadic x=2^k, each prime in (x/2,x] divides binomial(x,x/2)<=2^x; telescope over dyadic intervals and use the next power of two. This estimate needs no prime distribution hypothesis.

**Combined theorem.** For each integer z>=3 put y=z³ and

    M=lcm(M(z,z-1), M(y,2)).

There exists a hard-quarter odd square n with log n<16z³ for which:
* D_n is a square in Q_p at every prime p<=z (including 2);
* D_n is a square in Q_p at every odd prime p<=z³ whose actual leading digit is 2 (indeed also digit 1);
* for every prime 5<=p<=z³, independently of its leading digit, the actual seed satisfies 3(2^n+1)=9 mod p, so its character is +1, never singular.

The first two assertions follow from the lemma and dyadic result, and the last from n=1 mod p-1. For the bound,

    log n < 2 log 172
            + (2+(z-1)(z-2)) theta(z)
            + 4 theta(z³)
          <= 2 log 172 + 20(log 2) z³
          < 16 z³.

The construction gives an unbounded sequence because M is divisible by all odd primes <=z³. In particular, along an unbounded sequence of hard-quarter degrees beyond any fixed certificate range, any actual local witness must exceed (log n/16)^(1/3), and any second-band witness (including a singular one) must exceed log n/16. These are simultaneous lower bounds, not existence assertions. More generally section 2 yields a tradeoff for any leading digit cutoff b and prime cutoff y. The bound applies to actual local squareclasses, not only nonsingular negative signs.

One can sharpen the asymptotic constant using PNT: M(y,2) divides lcm(1,...,y), so its log is at most psi(y)=(1+o(1))y. Also log M(z,z-1)<= (1/2)sum_(p<=z)p² log p+O(theta(z)) <= (1/6+o(1))z³ by partial summation. Thus the same construction gives log n<=(7/3+o(1))z³. The explicit bound above does not depend on PNT.

## 3. Scope relative to the existing research

The qualitative fixed-prime obstruction was already obtained in #5/#8, #87 adds a near-half gap, and #163 restricts to a fixed two-prime power family with a different quantitative height bound. The present delta is an elementary congruence forcing the geometric remainder to be exactly 1 for *every* harmonic digit polynomial in the specified range (including repeated roots), an explicit dyadic placement of a root in a single residue class, and a simultaneous growing-cutoff theorem. It neither retains the two-prime-family restriction of #163 nor the near-half gap of #87. #265/#276 construct generic conductor countermodels; this construction uses the true F_n and true 2^n+1 but only at smaller prime ranges. #291 proves witness persistence on inflation families, not a covering theorem. No claims of absolute novelty beyond the reviewed PRs.

#228 and #278 give respectively a square-root-type exceptional-count bound and simultaneous high-multiplicity concentration over growing exponents. Neither forces an isolated exceptional root to disappear; our construction likewise does not show that an exception to their actual much larger prime pools exists. Their eligible primes are at subexponential rather than logarithmic size. Thus there is no contradiction with those results. For an isolated root the missing step remains a pointwise signed-character estimate at genuinely larger admissible primes, or an actual high-band/singular valuation escape.

#273/#283 supply conditional smoothed explicit-formula sufficient conditions at log conductor O(sqrt(n)). The elementary upper bound for the actual conductor of (2^n+1)/3 is O(n) in the logarithm, not O(sqrt(n)); an actual small-conductor assertion has not been proved. #258's vendor/grh/src/Statements.lean defines RiemannZetaZerosOnLine and PrimitiveDirichletLZerosOnLine and Main.lean states theorems riemannZeta_eq_zero_re and LFunction_eq_zero_re_of_isPrimitive of exactly these types. This matches the zero-location hypotheses named by #283, but does not by itself instantiate an explicit-formula inequality, certify its constants, or establish the conductor bound. We inspected the declarations and reported verification only, not the full vendored proof or a new composition. The argument here uses no GRH.

In particular #250 reports kernel-checked square roots through 6001 in a pinned composition, while #222 reports a much larger computational scan with small exceptions. Neither is an explicit global cutoff for the unknown exceptional set. No finite upper bound on that set or universal negative-sign claim is proved here.

## 4. Reproduction and handoff

From the PR checkout:

    python3 Yamamura/Research/check_quantitative_multiband_crt.py

Local exact replay (Python 3.13.5, stdlib only): PASS, 4.05 s / 95636 KiB peak RSS. z=3,5,7,11,13; degree bit lengths 75,337,971,3967,6539. 15 actual odd-prime leading-band checks, 61 all-digit remainders by independent full-exponent polynomial powering, 641 exact seed residues of which 42 actual band-two pairs. These are finite checks of congruences, not full exact discriminant computations. The local square conclusion follows from the proof above. No floating point arithmetic or probabilistic primality tests.

Lean 4.36.0 now contains `Yamamura.Research.QuantitativeMultibandCRT`: kernel-reduced exact smallest-control square, hard-quarter/height inequalities, CRT residue digits, leading-digit data, representative nonsingular seed residues, and replay dimensions. The monic harmonic divisibility/multiplicity lemma, resultant determinant bridge, full discriminant composition, and asymptotic height analysis remain unformalized. Local verification: PASS exact stdlib Python replay (15 actual odd-prime bands, 61 all-digit remainders, 641 exact seed residues including 42 actual band-two pairs); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). `Yamamura.Research.ExtensionPeriodInput` kernel-checks the period inputs: finite-field `x^(q-1)=1` for nonzero `x`, exponent collection `x^k=1 ∧ k∣T → x^T=1`, and the seed character collapse `2^n=2 → 3(2^n+1)=9=3²` nonzero for `p≥5`. First remaining formal goal: assemble these into `H | Q_n-1` with multiplicities; then compose #202's monic remainder determinant and the actual discriminant identity with #227. Next commands:

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The global pointwise existence obligation remains open. No proof graph promotion or fixed endpoint change.
