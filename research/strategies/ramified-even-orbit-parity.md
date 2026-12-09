# Ramified discriminant parity without even-orbit depth bounds

Refs #1 (target/exploration), #12, #40, #42, #80, #109. Primary role: mathematical research; orbit-degree valuation parity arithmetic is Lean verified, while unramified norm valuation is not. Candidate, not Lean-verified; no target/graph/route change.

## Exact claim

Let p be an odd prime, n=m p^a odd, a>=1, p∤m, h=floor(log_p m), b=floor(m/p^h), e=a+h. Write A=p^e F_n, G_j=1+X+...+X^(j-1), H_j=sum_(i=1)^j X^i/i, R=Res(G_n,A), t=v_p(A(1)). Let B=p^h H_m+[a=1]p^(h+1). All coefficients are p-integral.

For each nonidentity Frobenius orbit O on mu_m, let f_O be its degree and eta_O a representative in the unramified extension of degree f_O. Assume ONLY for the odd f_O that v_p(B(eta_O))<=h+1. There is no assumption on even-degree orbits, including arbitrarily deep simultaneous singularities. Then

    v_p(disc(F_n)) = a + min(a,max(0,floor((t-h)/2)))
                       + sum_{O: f_O odd} v_p(B(eta_O))  (mod 2).

In particular if gcd(G_m,H_b) over F_p has no irreducible factor of odd degree, the sum is zero with no lifting computations. If also H_b(1) != 0 mod p, t=0 and the parity is a. The conclusion remains true for every a of odd parity, irrespective of how singular the even-degree orbits are. The no-odd-factor condition is strictly weaker than the nonsingular condition; the example below is genuinely singular.

## Proof

F_n and G_n have no common root: for n>=2, at every root of unity z, multiply F_n by the largest power 2^s<=n. Its reduction at a prime over 2 is z^(2^s), a unit, because exactly one index has v_2(k)=s. The same argument gives A(1)!=0 (or use positivity). Thus all norms below are nonzero. The derivative F_n'=G_n and leading coefficient 1/n give disc(F_n)=(-1)^(n(n-1)/2) n p^(-e(n-1))R, so v_p(disc(F_n))=a+v_p(R) mod 2.

Group the nonidentity tame roots eta by Frobenius orbit. For one eta, K=Q_p(eta) is unramified of degree f. The fiber product C(eta)=prod_{xi in mu_(p^a)} A(eta xi) belongs to K: the roots xi are permuted by every automorphism over K (alternatively use the resultant of X^(p^a)-1 and A(eta X)). In particular v_p(C(eta)) is an integer. The entire orbit contribution is the norm N_(K/Q_p)(C(eta)), whose valuation equals f v_p(C(eta)). For even f this is even, independently of all depths and possible cancellation. This is the new point: no individual valuation calculation is required even in wild fibers.

For odd f use the coefficient comparison of #40, reproduced here. At eta xi the p^a-divisible indices contribute p^h H_m(eta^(p^a)); the constant is included in B exactly when a=1. The next layer, at p^(h+1), reduces to a finite logarithm times sum_{l=0}^{m-1} bar(eta)^(p^a l), which is zero for eta!=1 since p∤m. All lower layers have valuation at least h+2. Therefore v_p(A(eta xi)-B(eta^(p^a)))>h+1. Under the odd-orbit-only bound, each evaluation has the seed valuation; Frobenius does not change it. The whole orbit contributes f p^a v_p(B(eta)), of parity v_p(B(eta)). If gcd(G_m,H_b) has no odd-degree irreducible factor, reduction of B to H_b(X^(p^h)) shows all odd orbits are units. No assumption on the even ones is needed.

The identity tame fiber is treated exactly, even at deep singularity (the Taylor mechanism from #12/#42). For xi primitive of order p^j, 1<=j<=a, let pi=xi-1. The identity F_n(1+T)-F_n(1)=sum_{l=1}^n binom(n,l)T^l/l follows by integrating F_n'(1+T). For l with r=v_p(l), its normalized summand has valuation at least h+2a-2r+p^r/phi(p^j): use l binom(n,l)=n binom(n-1,l-1) and v_p(pi)=1/phi(p^j). This lower bound is strictly minimized at r=j: its successive difference is -2+p^(r-j+1); negative for r<j and positive for r>=j since p>=3. Within r=j only l=p^j attains the minimum, by Lucas applied to binom(n-1,p^j-1) (p^j|n). Hence

    v_p(A(xi)-A(1)) = h+2(a-j)+p/(p-1).

This is not an integer, so it cannot cancel against A(1), whose valuation is t. The norm over the primitive p^j layer has valuation min(phi(p^j)*t, phi(p^j)*(h+2(a-j))+p^j), respectively even or odd. The latter wins exactly when t>=h+2(a-j)+2. Counting j gives min(a,max(0,floor((t-h)/2))). Add the orbit contributions and the discriminant factor to obtain the claim.

## Uniform singular leading-band family

In F_11[X],

    H_5 = 9 X (X-4)^2 (X^2+X+1).

Here 4 has order 5, the quadratic is irreducible with roots of order 3, and H_5(1)=1. Consequently for every h>=1, odd m with
5*11^h <= m < 6*11^h, m=3 mod 4, 11∤m, 5∤m,
and every positive odd a, n=m*11^a has n=1 mod4 and odd v_11(disc(F_n)). If 3|m, the normalized resultant is singular modulo 11, but its only singular nonidentity tame orbit has degree 2; its depth does not matter. In particular m=63 gives an infinite tower (a=1,3,5,...). A direct independent full 692-dimensional multiplication determinant for n=693 gives v_11(R)=22 and v_11(disc)=-1361. This proves parity even though the ordinary nonzero-resultant test fails. It does not establish novelty of every individual degree or that #40 fails on the seed.

## Fixed-multiplier residual sieve

If m is prime and ord_m(q) is even for an odd prime q>m, all nonidentity tame orbits are even. For a=1, if q does not divide the numerator of H_m(1), the identity fiber is a unit. Thus disc(F_(mq)) has odd q-valuation, irrespective of whether q divides the enormous harmonic resultant P_m. More generally for composite m the all-even criterion holds when ord_r(q) is even for every prime r|m.

For #109, m=17: ord_17(q) is even unless q=1 mod17. The only hard-class q>17 dividing numerator H_17(1) is 37 (L H_17(1)=37*1138979); its independent p=7 first-band witness is n mod7=6. Thus all residual possible exceptions at m=17 must satisfy q=1 mod68.

For m=19: ord_19(q) is even whenever q is a quadratic nonresidue modulo 19. The only hard-class q>19 dividing L H_19(1)=3*37*7440427 is 7440427, with independent second-band p=5 witness n(2^n+1)/3=3 mod5. Thus remaining possible exceptions at m=19 require q=3 mod4 and (q/19)=+1. This restricts the residue classes of unknown prime divisors, not a factorization of either cofactor. It is not a complete family theorem.

## Verification / limits

Replay python3 Yamamura/Research/check_ramified_even_orbits.py (Python 3.13.5, NumPy 2.3.5, SymPy 1.14.0). Local standalone replay: one full singular 692-dimensional norm; 129 independent identity-layer quotient determinants, including the deep control n=21,p=3,t=3; 42 additional full-resultant parity checks for n=5,9,...,201, p in {3,5,7,11,13} dividing n and no odd common factor; both identity exceptions and their exact factor lists. Determinant algorithm uses unit-pivot Schur complements modulo p^6 and divides out p from every row of an all-nonunit block, failing rather than guessing if precision is exhausted. No floats or probabilistic primality tests in these checks.

Lean/lake/elan unavailable, cache, standard unit tests and verifier NOT RUN. First formal obligation: valuation of an unramified norm equals residue degree times the integer valuation, then partition the resultant by tame Frobenius orbits and connect #40/#42's candidate coefficient/Taylor lemmas. Replay script and then lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. For the remaining mathematical obstacle, investigate odd-degree singular orbits and pointwise coverage of square degrees; the parity criterion alone does not give a witness for arbitrary even a or for prime squares. Keep candidate status and do not merge without review/verification.
