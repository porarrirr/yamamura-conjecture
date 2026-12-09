# Segmented factorwise square-character sieve

Refs #1 (target/exploration), #2, #4, #52, #143, #151. Primary role: refutation research (scoped exact search). The target, graph and route are unchanged. This extends #52's finite range; it is not a global proof.

## Factorwise compression lemma

Let n=s² for an odd integer s>1, p an odd prime, q=p^e<=n<pq and n=p^a d with p∤d. Write G_j=1+X+...+X^(j-1). The derivative is G_n, so D_n=n q^(-(n-1)) Res(G_n,q F_n), with square prefactor. For e>0, q F_n reduces to H_m^q over F_p, where m=floor(n/q) and H_m=sum_(j=1)^m X^j/j. For e=0 use H=F_n mod p and q=1. The identity G_n=(X-1)^(p^a-1) G_d^(p^a) implies that the resultant is zero if a>0 and H(1)=0. Otherwise its reduction equals Res(G_d,H): Frobenius powers are the identity on F_p and the nonzero identity-root factor has exponent divisible by p-1.

If e>0, strip X from H using Res(G_d,X)=1 for odd d. Call the resulting polynomial h. Suppose h=c product_i f_i^b_i, with monic positive-degree f_i. Factorization need not be irreducible or coprime for this lemma. Since d is odd, c^(d-1) is a square. Thus
chi(Res(G_d,h)) = product_i chi(Res(f_i, G_d mod f_i))^b_i
when all factors are nonzero, and equals 0 if any factor is zero, including even multiplicity. Reciprocity has positive sign since d-1 is even, and monicity removes the leading coefficient in the remainder formula. For an unsplit nonmonic h use lc(h)^(d-1-deg B) where B=G_d mod h, as in #52. This proves exact factorwise compression; in particular an even-multiplicity zero cannot be silently discarded.

In R=F_p[X]/(f), write x=X mod f and g_k=sum_(j<k)x^j. If x^L=1 and g_L=0, g_(d+L)=g_d, so the character is periodic (for odd d). Test both identities exactly before using a cache, with full binary-doubling fallback for any factor without a period. For irreducible f distinct from X and X-1, the minimal positive geometric period equals ord(x), dividing p^deg(f)-1: (x-1)g_L=x^L-1 and x-1 is invertible. For f=X-1 the minimal period is p. Separate factor periods can be much smaller than a common period of the entire polynomial. Factor multiplicities are carried outside the cache. The factor generator uses SymPy, but C++ multiplies every utilized factorization back to h, checks positive multiplicities, nonzero constant terms and monicity; irreducibility is not needed for correctness. If no factors are supplied, it uses h directly.

Only chi=-1 is a certificate; singular or positive rows survive. The dyadic skip is precisely the third-quarter complement from #52 and #4. Conditional on their dyadic formula, all skipped degrees have a nonsquare discriminant in Q_2. We independently check odd-prime arithmetic, not the dyadic proof here.

## Exact executed scope

GCC 14.2.0, Python 3.13.5, SymPy 1.14.0. Commands from repository root:
```
python3 Yamamura/Research/make_segmented_square_factors.py > /tmp/square_factors.txt
g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/segmented_square_character_sieve.cpp -o /tmp/segmented_square_sieve
/tmp/segmented_square_sieve 3 1000001 257 /tmp/square_factors.txt
/tmp/segmented_square_sieve 10000003 15000001 257 /tmp/square_factors.txt
/tmp/segmented_square_sieve 15000003 20000001 257 /tmp/square_factors.txt
/tmp/segmented_square_sieve 20000003 25000001 257 /tmp/square_factors.txt
/tmp/segmented_square_sieve 25000003 30000001 257 /tmp/square_factors.txt
python3 Yamamura/Research/check_segmented_square_witnesses.py
```
All intervals include both odd endpoints. Every odd root in the four new intervals was processed, no sampling.

| Odd-root interval | Total | Dyadic-hard | Odd-prime survivors | Last witness prime | Time / RSS |
|---|---:|---:|---:|---:|---:|
| 10000003..15000001 | 2500000 | 646844 | 0 | 127 | 9.30 s / 5952 KB |
| 15000003..20000001 | 2500000 | 346823 | 0 | 149 | 6.84 s / 3900 KB |
| 20000003..25000001 | 2500000 | 823180 | 0 | 109 | 33.62 s / 5868 KB |
| 25000003..30000001 | 2500000 | 470506 | 0 | 149 | 9.51 s / 3904 KB |
| Total | 10000000 | 2287353 | 0 | 149 | |

The first, second and fourth runs were executed concurrently; the third was interrupted by the initial tool timeout and independently rerun to completion (exit 0). The small control (3..1000001) also returned exit 0 and last witness prime 109. Each of the five completed runs checked 39 full quotient-ring determinants for each odd prime <=61 (663 comparisons per run, 3315 total repeated controls). All assertions passed; no -DNDEBUG used. Compiler emitted a signed/unsigned comparison warning in direct() only, with n>=3 and q<=n, no arithmetic error. Factor generation and independent witness checks ran successfully. The four witness checks use a distinct SymPy polynomial remainder modulo (X-1)H, followed by division by X-1 and direct resultant, no factorwise cache. Output:
```
14720893 216704690717449 127 51 28
15642081 244674698010561 149 22 51
21352025 455908971600625 109 2 52
29844871 890716325006641 149 81 71
```
Columns: s,n,p,m,residue. Independent check time 3.06 s / 129940 KB. For all four, Euler criterion is -1. No claim that every smaller prime gives a local square; zero normalized resultants are not decided by this sieve.

Combining with #52's reported earlier coverage (not rerun in full here) gives conditional finite coverage of all 15,000,000 odd roots 3..30000001, maximum degree 900000060000001. New coverage 10,000,000 roots, of which 7,712,647 use the previous dyadic formula and 2,287,353 use new exact odd-prime certificates. This is not a Lean-checked finite theorem.

## Handoff

Lean/lake/elan absent in the execution container; lake cache, repository unit tests and verifier NOT RUN. The committed source is a transcription of the executed local source, not independently replayed from the GitHub checkout. First unresolved formal goal: multiplicativity of resultant under a monic factorization and character transfer in ZMod p, explicitly retaining the zero case for even multiplicity; then periodic geometric sum lemma (#52), then certificate replay. Next commands: reproduce the seven commands above; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. The remaining mathematical obligation is a pointwise witness prime for every odd square, not just greater finite coverage. No proof-graph, status, target or result changes.
