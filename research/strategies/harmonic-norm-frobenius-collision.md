# Frobenius support of harmonic norms, without factoring them

Refs #1 (target/exploration), #40, #42, #54, #98, #109. Primary role: mathematical research. No Target, graph or selected-route change. Prose candidate, Lean verification NOT RUN.

## Claims

Let m be an odd prime, L=lcm(1,...,m), G_m=1+X+...+X^(m-1), H=L sum_(k=1)^m X^k/k, R=Res(G_m,H), Y=H(1). The polynomial H is the *harmonic* polynomial, not L F_m.

1. For every odd prime m<=101, every prime q>m dividing R satisfies q=1 mod m. The huge integer R need not be factored. Moreover gcd(R,Y)=1 for all 25 multipliers.
2. For m in {17,19,23,31}, for every prime q>m, H mod q has at most one zero on the nonidentity m-th roots of unity over an algebraic closure. Thus the two unresolved composite cofactors of #109 have only primes q=1 mod m, and each has exactly one singular nonidentity root. This does not assert that those prime factors occur to exponent one.
3. For every odd prime m<=43 and every prime q>m with q not congruent to 1 mod m, disc(F_(mq)) is nonsquare. More generally disc(F_(m q^a)) is nonsquare for every positive odd a, except the scope exclusion (m,q)=(7,11), a>=3. This uses the published sign result for degrees not 1 mod 4. No conclusion is claimed about this excluded tower or arbitrary split q. For m<=101, the same odd-exponent result holds if in addition q does not divide Y.

## Algebraic support lemma

For r coprime to m let H_r be the reduction of H(X^r) modulo X^m-1, and put
    C_(m,r)=gcd(R, Res(G_m,H+H_r), Res(G_m,H+2H_r)).
If a prime q>m and some nonidentity m-th root z over an algebraic closure of F_q satisfy H(z)=H(z^r)=0, then q divides C_(m,r). Indeed z is simultaneously a root of G_m and all three second arguments; integer resultants commute with reduction. This is a necessary condition, not an equivalence.

Suppose q|R and q not congruent to 1 mod m. Then there is a primitive m-th root z with H(z)=0. Its Frobenius orbit contains z^(q^j) for every j, each also a zero of H. The cyclic group (Z/mZ)^* has a unique subgroup of each prime order ell|m-1. Choose any prime ell dividing ord_m(q), and let r be any generator of that subgroup. Then r=q^j mod m for some j, hence q|C_(m,r). Thus it suffices to compute one integer gcd per prime divisor of m-1, not to factor R or enumerate q. If every prime divisor of each such gcd is 1 mod m, q cannot be nonsplit.

For claim 2, check all r=2,...,m-1. Any two distinct nonidentity roots are z,z^r for such an r; their simultaneous vanishing would force q|C_(m,r)=1. This is stronger than just excluding non-split primes.

## Exact checks and positive control

The companion script computes 53 prime-subgroup gcds for all 25 odd primes <=101. The only nonunit gcds with the chosen smallest subgroup generators are (m,ell,r,g)=(29,2,28,59^2),(47,23,2,283),(53,13,10,107); each prime divisor is 1 modulo m. All remaining gcds equal 1. For m=17,19,23,31 it also checks every nontrivial r, all gcds equal 1. The base R values for m<=43 are independently recomputed as multiplication determinants on Z[X]/G_m using fraction-free Bareiss elimination. No probabilistic prime test is needed.

Positive collision control: m=29,q=59 has H(16)=H(48)=0 mod 59, with both 16,48 of order 29. This disproves the unqualified claim that every harmonic norm has at most one singular root. The correct subgroup criterion still proves the split support result for m=29.

In #109 the residual cofactors C17 and C19 divide R17,R19 respectively. Therefore any unresolved prime q dividing either cofactor must satisfy q=1 mod m; and if q also gives n=mq=1 mod 4, then q=1 mod 68 for m=17 and q=39 mod 76 for m=19. The single-root result reduces the ramified singular analysis to one tame root, with identity root a unit by gcd(R,Y)=1. The cofactors themselves remain unfactored and the local parity at their factors is not settled.

## Consequence for odd exponent towers

Let n=m q^a, a odd, q>m and q not congruent to 1 mod m. Restrict to n=1 mod 4, since the other cases follow from Proposition 1 of Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39 (https://math.colgate.edu/~integers/z39/z39.pdf). Set A=q^a F_n and B=H/L+[a=1]q. At each n-th root z=omega xi (omega^m=1, xi^(q^a)=1), in the normalized q-adic valuation,
    v_q(A(z)-B(omega^(q^a)))>1.
For clarity: the top coefficient layer is H(omega^(q^a))/L; the constant q^a is included when a=1. The next layer is q times the sum over indices k=q^(a-1) j with 1<=j<=mq, q not dividing j. Its reduction after dividing by q is
    (sum_(r=1)^(q-1) beta^r/r)(sum_(l=0)^(m-1) beta^(ql)),
where beta is the residue of omega^(q^(a-1)). This is zero by the geometric sum if omega !=1, or by pairing r and q-r if omega=1. Remaining layers have valuation >=2. This is the #40 comparison specialized to m<q, including its exponent-one constant correction.

By the support lemma, all nonidentity tame evaluations B are units. If v_q(B(1))<=1, the strict comparison makes all the nonidentity wild evaluations of A at the identity tame root have valuation v_q(B(1)). Since there are q^a-1 of them,
    v_q(Res(G_n,A))=(q^a-1)v_q(B(1)),
an even number. The discriminant identity F_n'=G_n gives
    D_n=n q^(-a(n-1)) Res(G_n,A)
for n=1 mod 4. Therefore v_q(D_n) is odd (a is odd). This establishes nonsquareness.

When q does not divide Y the hypothesis is automatic. For m<=43 we instead exhaust all primes dividing Y by exact multiplication and recursive Lucas primality certificates. In the hard class mq=1 mod 4, q>m and q not congruent to 1 mod m, the entire exceptional list (m,q,v_q(Y)) is
    (3,11,1), (5,137,1), (7,11,2), (11,863,1), (13,29,1),
    (17,37,1), (19,7440427,1), (23,583859,1),
    (41,85691034670497533,1).
Every row satisfies v_q(Y+qL)=1 by exact integer division. Hence a=1 is covered for all nine rows, and a>=3 odd is covered by v_q(Y)=1 in all but the stated (7,11) exclusion (consistent with #42). The primality certificates use full factorizations of each large N-1 into smaller certified primes and a witness a with a^(N-1)=1 mod N and gcd(a^((N-1)/r)-1,N)=1 for each r|N-1. Any prime divisor of N must then have multiplicative order N-1, forcing it to equal N. Trial division verifies the leaves. This establishes claim 3 for unbounded q, not a finite sieve. The published A_n containment turns all these nonsquare instances into the corresponding Yamamura instances.

## Verification and next obligation

Replay: python3 Yamamura/Research/check_harmonic_frobenius.py (Python 3.13.5, SymPy 1.14.0). Local replay PASS, 14.63 seconds, 140020 KiB peak RSS. The first attempt used expected gcds for different subgroup generators and failed (m=29,ell=7); the corrected checker verifies the actual gcd factors instead. A second attempt exposed m=47,r=2's split collision. Final replay certifies all 25 multipliers, 53 subgroup gcds, all r for four multipliers, 13 independent base determinants, exact Y factorizations and nine exceptional identity evaluations, with the explicit collision control.

Lean/lake/elan unavailable and git ls-remote fails DNS. Lean, cache, standard repository tests and verify.py NOT RUN. First formal goal: reduction of an integer monic resultant modulo q plus the common-root criterion, then the Frobenius orbit/subgroup argument; formalize #40's strict comparison and discriminant connection. Next commands:
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
Candidate status only. No formal or linked graph declarations.

Remaining obstacle: the split factors of C17,C19 and, more generally, split q|R. A unique singular tame root is not a proof of odd discriminant valuation: its valuation may cancel the odd valuation of n. The next step is to derive and check the exact normalized unit at that single root, or find a second independent local witness. Pointwise odd-square degrees remain unsolved. No complete proof or counterexample to the conjecture.
