# Quantitative obstruction to small local witnesses

Refs #1, #2, #5, #14. Primary role: refutation research (exploration). This strengthens the fixed-set obstruction by an adaptive modulus and an effective bound on the degree; it does not refute the target. No route, graph or target changes. The mod-8 cyclic determinant facts are Lean verified; the resultant/factor-degree criterion and averaging argument remain prose candidates.

## Statement

For every integer B>=3 let W=B+sum_{3<=p<=B, p prime} p. There is an odd square n>B such that

* log n <= 2001 W;
* disc(F_n) is a nonzero square in R and in Q_p for every prime p<=B.

Consequently there are arbitrarily large odd square degrees for which every local nonsquare witness prime exceeds c sqrt(log n log log n) for an absolute c>0 (or there is no witness at all). In particular no bound o(sqrt(log n log log n)) suffices uniformly. This does not establish an upper bound or show a rational square. It improves #14's fixed-modulus construction quantitatively; #14 also treats prime-square degrees, which this effective bound does not claim.

## 1. Local criterion (independent derivation)

Write G_n=1+X+...+X^(n-1). F_n'=G_n, so for n=1 mod 4 and q a positive integer,
D_n=disc(F_n)=n q^(-(n-1)) Res(G_n,q F_n).
For odd square n the prefactor is a rational square.

For odd p<=n put q=p^e<=n<pq and m=floor(n/q). In Z_(p)[X], q F_n reduces modulo p to H_m^q where H_m=sum_{i=1}^m X^i/i over F_p: only exponents qi have surviving coefficients. Suppose n=1 mod p and n=1 mod (p^d-1) for every degree d of a distinct irreducible factor of H_m. Each root alpha of H_m belongs to F_(p^d) for one such d. At alpha=0, G_n(alpha)=1. At alpha=1, G_n(alpha)=n=1. Otherwise alpha^(n-1)=1, so G_n(alpha)=(alpha^n-1)/(alpha-1)=1. This works also for repeated roots, using their multiplicities in the resultant product. Since n-1 is even, reciprocity and the product formula give Res(G_n,H_m)=lc(H_m)^(n-1), a nonzero square in F_p. Raising to q preserves the residue (Frobenius). Hensel's lemma and the square prefactor yield the local square in Q_p.

At 2 we need only the third dyadic quarter. Let Q=2^k>=8, 3Q/2<=n<7Q/4, n odd. In the cyclic ring (Z/8)[X]/(X^n-1), with T multiplication by X,
QF_n(T)=T^Q(I+2U+4V),
U=T^(-Q/2)+3T^(Q/2),
V=T^(-3Q/4)+T^(-Q/4)+T^(Q/4).
This follows by retaining exactly those denominators with 2-adic valuation >=k-2. T has determinant 1. All the nonidentity shifts have trace zero. The sum of the order-2 principal minors of U is -3n: the individual shifts have no 2-cycles since Q<n, and the two opposite shifts give n unordered pairs, each contributing -3. Column expansion mod 8 now gives det(I+2U+4V)=1-12n=5.
The underlying principal-minor expansion, zero trace/zero diagonal facts for
nonidentity cyclic shifts, and sparse cyclic quadratic coefficient formula are
kernel-checked in `Yamamura.Research.Mod8DeterminantExpansion` and
`Yamamura.Research.CyclicShift`; their exact application to the multiplication
operator in the quotient ring remains unformalized. The evaluation at 1 is 1+2+6+3*4=5 mod 8. By multiplicativity for X^n-1=(X-1)G_n, Res(G_n,QF_n)=1 mod 8. This is a unit square in Q_2. In particular the rational resultant is nonzero. For odd n all roots of G_n pair by complex conjugation, so its nonzero resultant with a real polynomial is positive. Thus D_n>0 for odd square n.

## 2. Adaptive modulus and averaging

All logarithms natural. Set T=1000 W, eps=log(1+1/(16B)). For each real t in [T,2T] consider I_t=[exp(t),exp(t+eps)]. For each odd prime p<=B define r_p=t mod log p in [0,log p), and let M_p(t) be the set of possible leading base-p digits m=floor(x/p^floor(log_p x)) as x runs through I_t. There are at most three digits: before any p-power boundary, x/p^floor(log_p exp(t)) varies by <=p/(16B)<=1/16; if a p-power is crossed the new digit is 1, and no second power can be crossed. Each digit is <=2 exp(r_p), including after a reset.

Define L(t) as the lcm of 8, all odd primes p<=B, and all p^d-1 for each p, each m in M_p(t), and each degree d of a distinct irreducible factor of H_m over F_p. The sum of distinct factor degrees of H_m is <=m; this uses only existence of factorization, not any splitting theorem. Hence
log L(t) <= log 8 + sum_p (1+6 exp(r_p)) log p.
In contrast the fixed modulus uses all degrees up to p-1, regardless of the actual polynomial. The narrow interval makes the cost linear in the actual leading digit rather than quadratic in p.

The nonnegative periodic function f_p(t)=(1+6 exp(r_p)) log p has period log p and mean log p+6(p-1)<=7p. An interval of length T intersects at most T/log p+2 periods, so its integral is <=14 p T because T>=2 log p. Summing bounds the integral of sum f_p on [T,2T] by 14WT.

Restrict to t with fractional log_2(exp(t)) in [log_2(3/2),log_2(13/8)]. This is a periodic union of intervals with relative measure log(13/12)/log 2 > 0.115; on [T,2T] it occupies >= T/10 (discard at most two periods; T>=6000). Every I_t there is inside a third dyadic quarter, since (13/8)(1+1/(16B))<7/4. Nonnegativity and averaging give at least one such t with sum f_p(t)<=140 W. Therefore L(t)<=8 exp(140 W).

The interval of possible square roots has length exp(t/2)(sqrt(1+1/(16B))-1) >= exp(500 W)/(48 B)>8 exp(140 W)>=L(t). It contains an integer s=1 mod L(t). Set n=s^2. This is an odd square in I_t, n>B and log n<=2T+eps<=2001 W. By construction n=1 mod p and p^d-1 for every factor degree of its actual H_m. Section 1 handles every odd p<=B and the dyadic place. This proves the statement, without any independence or equidistribution assumption on logarithms.

## 3. Inversion

The elementary Chebyshev bound pi(B)=O(B/log B) implies W=O(B^2/log B). Thus log n<=C B^2/log B and n>B, so degrees tend to infinity as B tends to infinity. Writing x=log n, the inequality implies log B >= (log x)/3 for sufficiently large x (from x<=C B^2), and B^2>=x log B/C>=x log x/(3C). All witnesses exceed B; the asserted lower bound follows. The only external analytic ingredient for the asymptotic form is Chebyshev's estimate; the explicit finite bound in W does not need it.

## 4. Reproduction, limits, handoff

Run `python3 Yamamura/Research/check_adaptive_modulus.py` (Python 3.13.5, SymPy 1.14.0). The exact integer search samples a fixed narrower subinterval of each dyadic band, using irreducible factor degrees, then independently computes G_n mod H_m by binary doubling and the Euclidean resultant. It checked B=3,5,7,11,13,17,19,23,29,31,43,53, covering 12 constructed degrees; all odd local residues are nonzero squares. For B=53 the adaptive modulus is 97 bits versus 19127 bits for the full fixed modulus; n is 264 bits:
23158417848340195027560560059551998664901016841570035910371670355751371628635201.
It is NOT a counterexample: p=59, m=28, residue 43 is a nonresidue. The dyadic check here uses the proof in section 1, not an enormous determinant. Runtime 5.84 s, peak RSS 130864 KB. This experiment verifies instances, not the general averaging argument.

Lean/lake/elan absent; cache, unit tests and verify.py NOT RUN. No formal declaration claimed. First formal obligations: resultant reduction from q F_n to H_m^q and the factor-degree criterion with multiplicities; then the application of the now-formalized cyclic determinant mod 8; analytic interval averaging and Chebyshev bound separate. Next commands in Lean v4.36.0 checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. The first positive mathematical obligation remains an n-dependent witness upper bound or a global nonsquare argument, particularly for square degrees. This obstruction rules out a quantitatively wider family of proposed small-prime bounds, not all degree-dependent methods.
