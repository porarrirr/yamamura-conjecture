# Joint power-resultant rank obstruction for odd Frobenius orbits

Refs #1 (target/exploration), #197 (single rational ratio), #2/#151 (normalized discriminant resultant). Primary role: mathematical research. Candidate only, not Lean-verified. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541593554.

## General rank obstruction

Let m>=2, p>m prime, d>1 odd coprime to p, and f=ord_d(p). Define

    h_m(X)=sum_{j=1}^m X^(j-1)/j,
    P=L h_m, L=lcm(1,...,m),
    R_k=Res(P(X),P(X^k)).

Suppose z of exact order d in the algebraic closure of F_p is a root of h_m. For every positive integer k belonging modulo d to <p>, z^k is a Frobenius conjugate of z, hence also a root of P. The irreducible minimal polynomial of z over F_p has degree f and divides both reductions P and P(X^k). All leading coefficients remain units because p>m.

The Sylvester matrix over F_p therefore has nullity at least f. For an integral square matrix whose reduction has nullity at least f, p^f divides its determinant: row-reduce modulo p using invertible row operations, lift to integer row operations with determinant prime to p, and factor p from each of at least f resulting rows. Consequently

    p^f | R_k,   p^f | Res(P,Phi_d).

The cyclotomic statement uses p coprime to d to identify the roots of Phi_d modulo p. Both bounds include R_k=0. This strengthens mere p-divisibility in #197 and works on the whole polynomial, avoiding factorization of P. It is only a useful finite certificate if at least one resultant used in the gcd is nonzero; the replay checks this explicitly.

If 2 and 3 belong to <p> modulo d then necessarily

    d | gcd(2^f-1,3^f-1),   f | phi(d),   f <= m-1.

Let g_m be gcd(|R_2|,|R_3|) with all prime factors <=m stripped by repeated division by integers 2,...,m. Any such singular orbit forces

    (m+1)^f <= p^f <= gcd(g_m, |Res(P,Phi_d)|)

provided g_m>0. This test requires no integer factorization of the resultants, and removes the need to enumerate candidate primes. It generalizes to any collection of powers in <p>. No assertion that 2 and 3 always lie in the subgroup is made.

## Complete finite-band theorem candidate

For 2<=m<=60, any prime p>m, any odd d>1 coprime to p, assume f=ord_d(p) is odd and 2,3 belong to <p> modulo d. Then h_m has no root of exact order d modulo p.

Proof: enumerate odd f=1,...,59 and divisors of gcd(2^f-1,3^f-1), retaining f|phi(d). The only possible pairs (f,d) are (11,23),(23,47),(35,71),(43,431). For every m with f<m, exact integer resultant computations give g_m<(m+1)^f in 111 cases. In the remaining 17 cases (f,d)=(11,23), m=44,...,60, gcd(g_m,|Res(P,Phi_23)|)=1. These contradict the necessary rank bound. There are 128 orbit/band comparisons in total. This is an unbounded-p exclusion under the stated subgroup and degree hypotheses; not a search only over small primes.

## Discriminant relevance

For odd n=1 mod 4, p not dividing n, p^e<=n<p^(e+1), m=floor(n/p^e), H_m=X h_m and G_n=1+...+X^(n-1), the usual leading-band congruence p^e F_n=H_m(X)^(p^e) mod p gives the local discriminant class [n Res(G_n,H_m)] when this resultant is nonzero modulo p. The normalization exponent e(n-1) is even. If 2 and 3 lie in <p> modulo n and ord_n(p) is odd, both conditions descend to every d>1 dividing n, so the theorem establishes nonsingularity in every band m<=60. More generally one may check these conditions only for orders whose Frobenius degree is <=m-1. This leaves the negative quadratic-character obligation separate.

Example n=2209=47^2, p=79, e=1, m=27. ord_47(79)=23, 2 and 3 belong to that subgroup; ord_2209(79)=1081>26. Thus neither nontrivial order can give a singular root. The independent exact modular resultant Res(G_2209,H_27)=41 mod 79, and (2209*41)^39=-1 mod 79. This certifies a local nonsquare, not claimed as new finite coverage of square degrees. The replay checks the resultant both by binary geometric-sum reduction (including leading-coefficient degree correction) and by the unreduced direct resultant.

## Reproduction and limitations

    python3 Yamamura/Research/check_joint_power_rank.py

Local exact run: Python 3.13.5 / SymPy 1.14.0; PASS, 128 comparisons, 17 cyclotomic refinements, both modular resultant controls; 18.10 seconds, peak RSS 136972 KiB. The committed script was transcribed from the local replay, not executed from a fresh checkout. Lean/lake/elan unavailable in the execution environment. Lean, cache, repository unittest and verifier NOT RUN.

First unresolved formal goal: for integer A,B with unit leading coefficients modulo p, prove p^f divides their integral resultant when their reductions share a monic factor of degree f (via Sylvester nullity and integral determinant divisibility). Then formalize orbit degree, the finite certificates, and link to the normalized resultant. Next commands from a checkout:

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No graph or active-route edits, no fixed Target or Result modifications. No assertion of complete conjecture. Future mathematical work: remove or weaken the simultaneous subgroup hypothesis, possibly using other small ratios from #197 with a joint rank certificate, and obtain pointwise negative characters rather than only eligibility. The local square escape examples in #158/#163 preclude relying only on a fixed finite set of primes.
