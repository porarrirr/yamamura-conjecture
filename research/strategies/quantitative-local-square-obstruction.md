# Quantitative simultaneous local-square obstruction in the hard dyadic quarter

Refs #1 (target, exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544289861, #151/#202/#227/#228/#245/#250/#258/#265/#273/#276/#278/#283/#289/#291. Primary role: mathematical research. Prose proof candidate, not kernel checked. The universal existence question remains open. Credit #245 for its stronger qualitative bounded shifted-order exclusion and arbitrary finite-prime local-square construction. The distinct delta here is a quantitative finite-field period construction valid irrespective of the leading digit, with an explicit height bound and simultaneous larger-scale exclusion of all bounded bands. No claims about novelty beyond the reviewed PRs.

## 1. Exact local period

Let n=s² with odd positive s, p odd prime, q=p^e<=n<pq (e>=0), m=floor(n/q), and H_m(X)=sum_(j=1)^m X^(j-1)/j in F_p[X]. Put G_n=1+X+...+X^(n-1), A=q F_n. All coefficients of A are p-integral and Abar=(X H_m)^q by Frobenius, including e=0. Since n=1 mod 4, disc(F_n)=n q^(-(n-1)) Res(G_n,A). The multiplier is a rational square.

For d>=0 let D(p,d)=lcm{p^j-1:1<=j<=d}, with empty lcm 1. Suppose every irreducible factor of H_m has degree <=d, and n=1 mod p D(p,d). Then every root of H_m is nonzero (constant coefficient 1) and is a root of X^D-1, since it lies in a finite field of degree <=d. Its multiplicity in H_m is <=m-1<=p-2. In characteristic p,
    G_(pD)=(X^D-1)^p/(X-1).
Here p does not divide D, so the non-one roots have multiplicity p and the root 1 has multiplicity p-1. Thus H_m divides G_(pD), even if it is inseparable. As pD divides n-1, G_(pD) divides G_(n-1), and G_n=1+X G_(n-1) implies G_n=1 mod H_m. Also G_n(0)=1. If m=1, the H_m assertion is vacuous.

By the resultant product formula, Res(G_n,A) mod p equals (1/m)^(q(n-1)) (the sign is + because n-1 is even): all root evaluations of G_n are 1. This is a nonzero square. Therefore disc(F_n) is a nonzero square in Q_p, by the odd-prime Hensel criterion. This uses the actual discriminant, not an auxiliary character; no singular lift is needed. In particular d=m-1 always suffices. No assumption on irreducibility of H_m or splitting type is needed.

## 2. Simultaneous construction with explicit height

For integer H>=3 set B=H³. Choose a fixed band bound M>=2, and let L be the lcm of:
- 1,2,...,B;
- p^j-1 for every odd prime p<=H and 1<=j<=p-2;
- p^j-1 for every odd prime H<p<=B and 1<=j<=min(p-2,M-1).

Then for every s=1 mod L, n=s² satisfies section 1 at every odd p<=H in its actual leading band (including all singular and high-band cases), and at every odd p<=B whose actual leading digit m<=M. Indeed p and D divide L and are coprime, so pD divides n-1. At p>=5 in band two the character is specifically chi_p(3(1+2^n))=chi_p(9)=+1, because p-1 divides n-1; it is never singular.

Set t=bitlength(L)+4. The interval [sqrt(3/2) 2^t,sqrt(7/4) 2^t) has length >2^t/12>L (the difference of square roots is 1/4 divided by their sum, which is <3). Choose its smallest integer s=1 mod L. Thus s odd, n=s² is in the strict upper-bounded third quarter at k=2t, and n tends to infinity as H grows. Since #227 gives the normalized odd-square discriminant unit 1 mod 8 in this quarter, it is also a square in Q_2. This yields actual local squares for all primes <=H, and all bounded leading bands at odd p<=B. Increasing t further gives arbitrarily large such degrees for any fixed H,M.

For explicit height at M=2 the third list is redundant: p-1<=B. Write psi(x)=log lcm(1,...,floor(x)) and theta(x)=sum_(p<=x) log p. Elementary psi(N)<=3N log 2: for integer N>=3 each prime power in (ceil(N/2),N] contributes its log prime to log binomial(N,floor(N/2)) by the factorial valuation formula, and at most one such power occurs per prime; induct on N using 3 ceil(N/2)+N<=3N. Base N=1,2 is immediate. Also theta<=psi. Consequently
    log L <= psi(B) + (H²/2) theta(H)
          <= (9/2) B log 2.
Since t<=log_2 L+5,
    log n < 2 log L + 10 log 2 + log(7/4)
          <= 9 B log 2 + 10 log 2 + log(7/4) < 8 B
for B>=27. (The last bound follows even from log 2<0.7 and log(7/4)<1.)

Hence for infinitely many hard-quarter odd squares n, all primes p<=(log n/8)^(1/3) are genuine local squares, and no second-band witness at any exponent can have p<=log n/8. This is a lower bound on necessary witness scale along a constructed sequence, NOT an upper bound on exceptions or a counterexample to universal existence. For fixed M>2, the added log weight is at most M(M-1)theta(B)/2, giving log n=O(M² B), so any fixed number of leading bands can be excluded simultaneously up to a constant times log n. All logarithms in the bounds are natural.

## 3. Relation to the requested pointwise problem

#228 and #278 bound exceptions in windows but allow isolated survivors. They do not imply emptiness or a finite cutoff; restricting to shorter windows does not help once the bound exceeds the number of parameters. #265/#276 give generic conductor/GRH barriers, #273/#283 give low-conductor sufficient conditions. This construction is complementary: it uses the exact exponential coupling n=s² and actual local resultant, not an arbitrary discriminant with a matching conductor. It proves neither that the actual conductor exceeds those thresholds nor that every variable-prime strategy fails. The unbounded prime search (including higher bands, singular primes and p>n) is still required. The lower bound can coexist with #291's persistent witnesses for certain inflation families.

#250 reports kernel certificates through s=6001 (n=36012001), while #222 reports computational e=2 coverage for 291<=s<=100000001, not a universal or kernel-certified theorem for that full range. #228/#278 derive the second-band criterion without p not dividing n by the monic resultant identity, unlike some statements of #151. #258 Statements.lean states RiemannZetaZerosOnLine and PrimitiveDirichletLZerosOnLine, with the latter restricted to 0<Re(s)<1 and primitive characters. The #283 zero-location assumptions have matching named propositions; this does not verify its explicit formula, analytic bounds, conductor restriction, or the #252 effective-estimate interface. None of those interfaces establishes the pointwise result for the actual seeds unconditionally in this note.

## 4. Verification and handoff

Replay: node Yamamura/Research/check_quantitative_local_square_obstruction.js

Hosted V8 exact BigInt arithmetic passed five constructions, 189 independent geometric remainders for all covered leading digits, and actual leading-band checks (6,9,18,7,9 covered odd primes). For (H,B,M)=(3,27,2),(5,125,2),(7,343,2) the degree bit lengths are 83,361,1001. For (5,31,4),(7,43,5), the controls give 189,355 bits; these last two are finite tests of the more general construction, not the B=H³ height estimate. The quotient geometric sum uses binary doubling, not enumeration of n roots. The checker validates finite-field consequences and exact quarter/congruence inequalities, not a huge rational discriminant or the analytic PRs. The script's floating log-height assertion is a nonessential sanity check; the bound is proved above.

Lean 4.36.0 now contains `Yamamura.Research.QuantitativeLocalSquareObstruction`: kernel-reduced exact smallest-control square, hard-quarter inequalities, CRT root/residue data, representative seed residues, and replay dimensions. The divisibility-with-multiplicity lemma, resultant transport, full local-square composition, quantitative height analysis, and bounded-band extension remain unformalized. Local verification: PASS exact V8 BigInt replay (five constructions, 189 geometric remainder checks, 49 actual covered odd-prime bands); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). `Yamamura.Research.GeometricDivisibilityInput` kernel-checks the recursion `G_(n+1) = 1 + X·G_n`, the divisibility transport `H ∣ G_n → H ∣ G_(n+1) - 1`, the characteristic-p inflation `(X^D - 1)^p = X^(pD) - 1`, and `X^a - 1 ∣ X^b - 1` for `a ∣ b`. First remaining formal goal: H_m divides G_(pD) including multiplicities (assembling these inputs with root multiplicities), then resultant transport (reuse #202/#227). Next commands: node Yamamura/Research/check_quantitative_local_square_obstruction.js; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. The pointwise mathematical obligation remains: find a degree-dependent witness beyond the constructed obstruction. Target/Result/proof graph/route/verifier unchanged.