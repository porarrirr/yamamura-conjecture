# Arbitrarily high actual packet rank on recurrent strict-Q3 towers

Refs [#1 scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7592609667), #89 (private seed factors), #300/#497 (different transfer regimes), #582/#584 (two-packet rank and detector pool), and #585/#589 (finite above-degree rank/cutoffs). This is mathematical exploration; no target, endpoint, graph, workflow or toolchain change.

## Statement

Fix an odd prime q and any finite bank S of rational primes. There is **one** odd square n₀ and a set K of nonnegative exponents with bounded gaps such that each n=n₀q^(2k), k in K, is in the strict third dyadic quarter and has nonsquare full discriminant. Along this same tower the rank of the actual independent conductor-packet columns, augmented by the full discriminant, tends to infinity. More precisely for all large n of the tower there are Ω_(q,S)(log log n) independent valuation rows on those columns; for each prescribed r, the first r blocks and the full column are independent for all sufficiently large n of the tower.

The packet-only ranks hold after deleting any fixed bank S. The augmented rank also holds outside S if the distinguished probe p_* splits its odd primes; the Gaussian prime-pool lemma in #584 supplies such a p_* for arbitrary S. Thus there is at least one odd full-discriminant prime outside the bank and arbitrarily many independent actual rows, not necessarily all odd in the full column. The proof constructs a fixed sequence of disjoint conductor blocks; higher blocks become available as v_q(n) grows. The proof also gives a **pointwise packet-only estimate** at prescribed odd square degrees with enough q-power divisibility, whether or not they lie on the constructed tower.

Bounded gaps and positive lower density refer to **exponents**, not integers or all square roots. A fixed bank is not a cutoff moving with the degree. The problem of selecting a full detector at an arbitrary hard n remains open.

## 1. An exact Band-2 formula

Write L=lcm(1,…,n), B_d=Res(Φ_d,L F_n) for d>1 dividing the odd n. Each B_d is nonnegative by conjugate pairs, and strict positivity follows whenever a claimed unit probe is nonzero. For odd square n, the discriminant and ∏ B_d have the same rational squareclass, by F_n'=1+X+⋯+X^(n−1), the leading coefficient 1/n, and the even exponent n−1 of L. A selected block column is the product of its B_d. All these integer columns are odd: the leading band at 2 is 1, and the normalized reduction is a unit scalar times a power of X.

Let p∤n be odd, P=p^e the leading p-power, and 2P≤n<3P. The reduction of P F_n is H₂(X^P) where H₂=X+X²/2. Frobenius permutes the primitive d-th roots; their product is 1; the scalar (L/P)/2 appears to the even power φ(d). Thus the Legendre sign of B_d is the sign of Φ_d(−2) when this is nonzero. For the full product it is the sign of S_n(a), a=−2 mod p and S_m(a)=1+a+⋯+a^(m−1), provided this is nonzero. These identities depend on the leading band, not on e=1.

## 2. Construct a full row that is zero on every chosen block

Choose an odd prime p_*≡3 mod 4, different from q, at which a_*=−2 has odd order M>1 with gcd(M,q)=1 and −1 a square modulo M. An entirely explicit choice is p_*=11, M=5 unless q∈{5,11}, in which case p_*=83, M=41 works. Set H=ord_M(q). For any j≥1, the product of H consecutive seed norms beginning with the conductor q^j is
```
∏_(i=j)^(j+H−1) Φ_(q^i)(a_*)
    = S_(q^H)(a_*^(q^(j−1))) = 1 mod p_*.
```
Indeed a_*^(q^(j−1)) still has order M, and q^H≡1 mod M. Every constituent is also nonzero, since q is coprime to M. Partition all sufficiently high layers into nonoverlapping consecutive blocks of this same length. At any degree n divisible by all their conductors and satisfying n≡−1 mod M, the full geometric value S_n(a_*)=−a_*^(−1). This is a nonresidue: the element a_* of odd order is a square and −1 is a nonresidue. Thus the p_* row on the r block signs and the full sign is exactly (0,…,0,1).

For the stronger arbitrary-bank assertion, apply the fixed-progression Gaussian prime existence lemma of [#584](https://github.com/porarrirr/yamamura-conjecture/pull/584), sections 1–2, with p_*≡−1 modulo every odd prime in S and modulo q. It gives arbitrarily large p_*≡3 mod 8 with (p_*−1)/2 supported on primes 1 mod 4. In the notation there the prescribed half is −1 modulo the squarefree modulus, so both it and twice it plus one are units. Since −2 is a square modulo p_*, its order M divides that odd half. It is nontrivial for p_*>3; q∤M; and CRT over the prime powers in M gives a square root of −1. By quadratic reciprocity every odd prime in S is a residue at p_*. The integer norm columns have no prime 2 factor, so no splitting condition at 2 is needed. This conditional-on-the-cited-pool step does not use the quantitative moving-window conclusion of #584.

## 3. One strict-Q3 tower for all ranks

Choose a large X=p_*^e with 1.24·2^j<X<1.25·2^j. Irrationality of log₂(p_*) supplies arbitrarily large e. Select any odd s₀ with s₀² in (2.49X,2.51X), s₀²≡−1 mod M, and p_*∤s₀. These fixed CRT restrictions are compatible and an allowed root occurs for all sufficiently large such X. No rank is prescribed when choosing n₀=s₀². This anchor is strictly Q3 and strictly in Band 2 at p_*.

Restrict k=H t. The congruence n₀q^(2k)≡−1 mod M persists. Strict Band 2 at p_* and strict Q3 are open conditions on the fractional parts of log_(p_*)n and log₂n. Therefore both persist when
```
t · (2H log₂ q, 2H log_(p_*) q)
```
returns to a fixed neighborhood of zero in the two-torus. Such return times have bounded gaps. The nonnegative orbit is dense in its compact orbit subgroup: approximate identity by differences of arbitrarily late close orbit points, then approximate each negative orbit point by nonnegative ones (a periodic orbit is immediate). Backward translates of a neighborhood by nonnegative orbit indices cover the subgroup. A finite subcover gives a bound on forward return gaps, valid from each starting time. No independence of reciprocal log frequencies is used. This fixes K **before choosing a desired packet rank**.

At every n on this tower, the p_* row is zero on every available block and negative on the full product, by section 2. Thus nonsquareness already follows. For exact finite controls one may also fix several other probes and append their phase coordinates; the same bounded-gap proof gives a smaller return set for those exact primes.

## 4. Pointwise packet ranks and logarithmic-logarithmic growth

For each packet let C_i be its positive integer product of the seeds Φ_(q^j)(−2). By [#89](https://github.com/porarrirr/yamamura-conjecture/pull/89), every layer except (q,j)=(3,1) has a private odd-valuation prime of exact order q^j for −2. The square-root gap for the alternating cyclotomic sum supplies a prime with odd valuation, and at q=3 the exceptional prime is removed first. Choose the starting index j₀ high enough that none of the private primes can lie in S. They do not divide any other layer. Thus the C_i are independent modulo the subgroup generated by S in Q*/Q*². The class −2 is independent of those positive classes by its real sign.

Any desired packet-sign vector, with + on the bank and − on −2, occurs on a nonempty reduced class of some common modulus m. Otherwise an annihilating relation among quadratic characters would contradict the independence just proved. The modulus can be taken as eight times the product of all distinct odd primes dividing the seed packets or the bank. The auxiliary primes are sought in I_n=(2n/5,21n/50). Every such prime is in Band 2 with e=1; for n an odd square and large, p>√n ensures p∤n. Since (−2/p)=−1, the order of −2 is even, and its full geometric value is nonzero for odd n. At any prescribed n containing the selected conductors, these are legitimate actual packet rows.

First fix r. The prime number theorem in fixed classes gives every standard basis row for r packets at every sufficiently large n containing them. On our single tower all those conductors eventually divide n. The p_* row then augments the rank to r+1, regardless of the full signs at these other probes.

There is a sharper quantitative conclusion that allows the number of packets to grow. If J is the largest layer index used, telescoping the positive seeds gives
```
∏_(j=1)^J Φ_(q^j)(−2) = (2^(q^J)+1)/3,
log m ≤ (log 2) q^J + O_S(1).
```
Take q^J≤c√(log n) with c a sufficiently small fixed positive constant, and include only complete packets of H layers. This gives r=(log log n)/(2H log q)+O_(q,S)(1) on the tower. The required q^J divisibility holds for all sufficiently large k because v_q(n) grows linearly in k while J grows logarithmically in log n.

Use the standard prime number theorem in progressions **with its exceptional term retained**, for m≤exp(c₁√(log n)) with c₁ sufficiently small. See [Assing, Analytic Number Theory, equation (45)](https://www.math.uni-bonn.de/people/assing/lectures/analytic_nt.pdf#page=89). On I_n it gives the main interval length divided by φ(m), the single possible real-zero term with character value −χ_*(a), and an exponentially small error. The same character and zero for m apply at both ends. By taking c₁ smaller than the error exponent, the main term dominates; prime powers are negligible. In a class with χ_*(a)=−1 the exceptional term only **adds** to the interval main term.

If the exceptional character is outside the span of the bank, −2, and the r packet characters, prescribe its negative sign independently. If it is in the span and involves a packet coefficient, the favorable packet signs are an affine hyperplane. They span dimension at least r−1, since their pairwise differences contain the kernel of the one nonzero linear equation. If the exceptional character involves no packet coefficient, it comes from a fixed finite character group independent of n. Its real zero stays bounded away from 1, so its contribution is negligible for large n even in an unfavorable class. These cases give at least r−1 independent packet rows at **every prescribed** sufficiently large odd square degree containing the chosen conductors. For fixed q this applies, for instance, to every sufficiently large pure q^(2k), without a Q3 or recurrence condition for the packet-only estimate. On our marked tower, p_* adds one independent row, giving augmented rank at least r, hence Ω_(q,S)(log log n).

Finally, Legendre probe rows are F₂ linear combinations of **actual rational-prime valuations**, not the valuation rows themselves. This follows from unique factorization, positivity of the integer norm columns, and the unit condition at the probes. If a probe splits every odd prime in S, the combination ignores all those prime rows. The columns are odd so row 2 is zero. This gives the advertised outside-bank ranks, with or without the full coordinate as specified.

## 5. Exact controls and what is not proved

Two four-packet anchors use single-layer blocks (H=1) and achieve augmented rank five:

| q | anchor n₀ | full probe | fixed prime cutoff | rows encoded with full bit last |
| ---: | ---: | ---: | ---: | --- |
| 31 | 6990130449 | 11 | 5 | 16, 17, 3, 12, 8 |
| 233 | 262421748403277758595689 | 59 | 7 | 16, 4, 29, 6, 7 |

All probe primalities are independently checked by recursive Lucas certificates, with independent geometric-sum doubling. An exhaustive **integer** phase screen on 1≤k≤10000 (no floating point) finds five more exact simultaneous returns at q=31 and fifteen at q=233; every return has rank five and the negative full row. This does not supply an effective upper bound on future gaps. See the exact primes and commands in the replay:
```sh
python3 Yamamura/Research/check_syndetic_packet_rank.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
Python 3.12.16/SymPy 1.14.0 exact replay passed in 3.52 s, including 494 affine exceptional-sign checks. Lean/Mathlib 4.36 verifies the inverse and telescoping formulae, augmented rank, the exceptional affine-kernel argument, the compact finite-subcover gap step, and the ten anchor masks and phase arithmetic. Ordinary verifier passed 4,258 jobs, both kernel replays, the import/axiom audit, and eight unit tests (8 direct, 2,991 transitive imports for the new module). The analytic prime distribution, choices of anchors, orbit closure, and connection to the full discriminant are mathematical proofs in this note, not a Lean endpoint.

This proves growing rank on a single constructed strict-Q3 tower and a pointwise estimate for partial packet rank; it does not tell which probe works on a prescribed arbitrary degree, or separate primes above a moving cutoff. The next pointwise obligation is to replace the free-CRT anchor/recurrence stage by an actual detector or independent noncancellation argument at the given degree.

## Lean verification status

`Yamamura.Research.SyndeticPacketRank` compiles under Lean 4.36 and is kernel-checked: geometric inversions and telescoping, rank augmentation over `ZMod 2`, the affine-kernel and compact finite-subcover arguments, anchor row masks, and phase arithmetic. Registered as graph node `syndetic-packet-rank-input`. The prime distribution input, orbit construction, and full discriminant linkage remain unformalized.
