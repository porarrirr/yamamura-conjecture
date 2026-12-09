# Arbitrary-precision stationary étale norm compression

Mathematical research; exploration, target node; refs #1, #2, #11, #24, #38. No route or proof-graph changes. The result below is a prose proof candidate, with exact BigInt experiments, not a Lean-verified theorem.

## Claim and hypotheses

Let p be an odd prime, n >= p, p ∤ n, q=p^e <= n < p q, m=floor(n/q), G=1+X+...+X^(n-1), A=q F_n. All coefficients of A lie in Z_p. Write H_m=sum_{j=1}^m X^j/j in F_p[X], and D=monic gcd(G mod p,H_m), d=deg D <= m-1. Define E=(G mod p)/D and C=Res(E,H_m) in F_p^*. This is a unit since G mod p is separable, so E and H_m are coprime. For n=1 mod 4, q^(n-1) disc(F_n)=n Res(G,A). Thus a nonzero modular singular norm, together with C, determines the exact p-local discriminant square class.

For each integer M>=1 let L=max(0,e-M+1), w=p^L, B=floor(n/w), and k=max(1,ceil((M-e)/2)). Let D* be **any** monic coefficient lift of D to Z_p, S=Z_p[X]/D*, x=X mod D*. For d=0 take the singular norm to be 1 and omit S. Otherwise x is a unit, x^n=1 mod p, and x-1 is a unit because p∤n. Choose u divisible by p^(k-1), with u=1 mod n. Then beta=x^u. In S/p^M S compute

    V = p^e + sum_{j=1}^B (p^(e-L)/j) beta^(w j).
    T_M = det(multiplication by V) mod p^M.

The divisions in V are p-integral (cancel powers of p first). If T_M != 0 modulo p^M, let a=v_p(T_M)<M and U=(T_M/p^a) mod p. Then v_p(Res(G,A))=a and its normalized unit is U C mod p. Consequently v_p(disc)=a-e(n-1) (n=1 mod4) and its normalized unit is n U C mod p. If T_M=0 mod p^M the only conclusion is a>=M. Increase M to recover the exact valuation/unit provided the resultant is nonzero. The dimension is d, and B < p^M when e>=M-1, while B=n<p^M if e<M-1. The dependence on a huge n is only through logarithmic-length exponents and these leading digits. The cost can still grow exponentially in M.

## Proof

1. Reduction: A mod p=H_m(X)^q by retaining exactly the indices divisible by q. G mod p is squarefree because X^n-1 is squarefree and G(1)=n. Hence Hensel lifts G=D_p E_p with monic D_p, E_p. The complementary resultant is a unit reducing to Res(E,H_m)^q=C since C lies in F_p.

2. Lift without factoring G: S is finite free and p-adically complete, with separable reduction. Hensel's lemma in S applied to Y^n-1 at x gives a unique alpha= x mod p with alpha^n=1, because n alpha^(n-1) is invertible. Since alpha-1 is a unit, G(alpha)=0. E_p(alpha) is a unit by coprimality, so D_p(alpha)=0. The map Z_p[Y]/D_p -> S sending Y to alpha is an isomorphism: both free ranks d, and its matrix mod p is the identity in the power bases. In particular Norm_S(A(alpha))=Res(D_p,A).

3. Approximate root: beta=x^u reduces to x mod p, since x^n=1 there and u=1 mod n. Moreover beta^n=(x^n)^u=1 mod p^k, by the elementary binomial congruence (1+p z)^(p^(k-1))=1 mod p^k. This holds in S, without requiring an irreducible D. The difference-of-powers factor for beta^n-alpha^n reduces to n x^(n-1), a unit. Thus beta-alpha lies in p^k S.

4. Stationary precision: A'=p^e G exactly. In the Taylor expansion A(alpha+Y), the linear coefficient is zero. For i>=2, i times the coefficient of Y^i belongs to p^e S by the derivative identity. In S[1/p], writing v=v_p(i), the i-th term at Y=beta-alpha lies in p^(e+i k-v) S. For p>=3 and i>=2, v<=i-2: if v=0 this is immediate, otherwise 3^v>=v+2 and p^v<=i. Since k>=1, i k-v>=2k. Therefore A(beta)=A(alpha) mod p^(e+2k), in particular mod p^M. This proves an arbitrary-precision version of #38's stationary congruence at k=1. It is important to apply this bound to the ORIGINAL polynomial A, not to a shortened polynomial with a different derivative.

5. Leading-digit truncation: terms whose indices j are not divisible by w have coefficient valuation at least M. The retained indices are w times 1,...,B, giving V above. Determinants commute with reduction, proving the norm formula and the valuation/unit claim.

6. The complement needs no degree-n polynomial: set h=m H_m (monic), compute G mod (D h) by binary geometric summation, and divide exactly by D to obtain E mod h. Then C=(-1)^((n-1-d)m) (1/m)^(n-1-d) Norm_{F_p[X]/h}(E mod h). This works for repeated roots of h and D=1 as well. In the replay this is independent of the direct full geometric quotient determinant.

## Frobenius descent and finite prefix theorem for odd square degrees

There is also a second, independent lift/evaluation option: take k=M, giving beta=alpha mod p^M. The map alpha -> alpha^w permutes the roots of D_p and is an automorphism of the unramified algebra S. Indeed the roots are prime-to-p torsion and the unique Hensel lifts of the roots of D; Frobenius on those residual roots permutes them. Equivalently the map reduces to an invertible Frobenius power on S/pS and maps D_p to zero. The norm is unchanged. Thus one can instead compute the norm of p^e + sum_{j=1}^B (p^(e-L)/j) beta^j. Do NOT use the reduced k for this second formula unless a separate precision proof is supplied.

Fix p, m, M and let T be lcm(p^f-1 : 1<=f<=m), which includes p-1. (One can reduce T by using actual irreducible factor degrees.) Suppose e>=M and p∤n. Then the singular norm modulo p^M is determined entirely by the first M leading base-p digits B=floor(n/p^(e-M+1)) and n mod T:

* D is determined by n mod T because each nonzero root of H_m is of order dividing T, 0 is never a root of G, and 1 is never a root of G under p∤n.
* In the fixed algebra S, the unique lifts of those roots have orders dividing T, so the exact alpha is independent of n once D is fixed. This follows from Hensel uniqueness for Y^T-1, and the fact its roots with residual order dividing n have order dividing n in characteristic zero. The constant p^e is zero mod p^M and p^(e-L)=p^(M-1), so the descended norm is determined by B and D alone.

For n,n' odd, p∤nn', with the same n mod T and same leading band, let r run over roots of H_m with multiplicities. At r not in D and r!=1, E(r)=G(r)/D(r), independent of n mod p. At r in D, E(r)=G'(r)/D'(r)=n r^(n-1)/((r-1)D'(r)). At r=1, E(1)=n/D(1). Hence C(n)/C(n')=(n/n')^J, where J is the sum of multiplicities of roots of H_m in D and at 1. The leading coefficient powers cancel because n-n' is a multiple of p-1, and the resultant signs agree because both degrees are odd. This reasoning also handles repeated roots of H_m via their multiplicities; r=0 contributes an n-independent unit. For odd square degrees n,n', n/n' is a square mod p, so C(n)/C(n') is a square.

**Consequence:** for p-free odd square degrees with e>=M, the pair consisting of the first M leading digits and n mod T suffices to determine either (a) exact valuation a of the normalized resultant and the unit square class, or (b) that a>=M. If (a), this determines the local discriminant square class because e(n-1) is even and n is a square. The normalized *unit itself* need not be invariant, only its quadratic character. For general n one can include n mod p in the state. This unifies all nonsingular and arbitrarily deep singular bands for p∤n, without separately inventing a digit formula per prime. It does not show every branch is eventually resolved uniformly, nor that fixed primes cover all n.

## Reproducible evidence

    node Yamamura/Research/stationary_etale_norm.js

Executed the exact source in a V8 isolate (BigInt only, no numerical approximation); no Node executable version measured in this execution. Results: 360 comparisons against full-degree quotient determinants for all n=1 mod4, p<=n<=69, p∤n, p in {3,5,7,11,13,17,19}, M in {1,2,3,5}; 24 singular comparisons, 2 nonzero at valuation >=2, 7 unresolved modular zeros. 102 further comparisons of stationary versus full-precision/Frobenius lifts for n in {945,1165,1205,1989,10^12+1,10^20+1}, same primes where p∤n, M=2,3,4. Four valuation-three cases from #38 recovered with normalized units 9,4,6 mod 11 and 6 mod 19 respectively. 600 independent pairs of odd square degrees at different leading exponents, in the same prefix/residue class, checked the prefix theorem (24 singular, 2 unresolved, 19 exact odd valuations; p in same set, m<=3, M=2,3; three prefix choices and five root residue choices per band). V8 elapsed 7266 ms including all checks; peak RSS unavailable. Initial prefix fixture failed because the square-root interval was too short; enlarged the construction scale by p^M, then replayed successfully. The initial failure was a fixture error, not a mathematical counterexample.

## Remaining obligations and handoff

* First Lean goal: formalize Taylor integrality bound for the polynomial derivative identity in an unramified finite free Z_p algebra. The arithmetic sublemma `stationary_exponent_bound` is kernel-compiled in `Yamamura.Research.StationaryEtaleNorm`. Next: Hensel lift and norm/resultant identification, then Frobenius descent and complementary quotient identity. Candidate only.
* p|n is excluded. Finite-digit automata can have arbitrarily long unresolved zero prefixes; need separate proof of termination bounds for families (or explicit adaptive witness).
* The global obstruction is still pointwise existence of a nonsquare local class for every remaining degree, notably odd square degrees. Fixed-prime obstruction (#5/#23) prevents a finite list of such automata from proving the conjecture on its own. Useful next task: use the prefix theorem to construct a degree-adaptive prime witness, not simply more fixed-prime tables.
* Lean 4.36, lake and elan unavailable locally; git ls-remote failed DNS. Cache, tests, standard verifier and Lean candidate NOT RUN. Next commands in a Lean-equipped checkout: lake exe cache get; lake env lean Yamamura/Research/StationaryEtaleNorm.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py. No target/result/graph/status edits and no formal declaration claimed.
