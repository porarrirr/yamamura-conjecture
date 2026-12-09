# Odd-order four-shift witnesses and a deterministic primitive candidate

Refs #1 (target/exploration), #151 (second-band bridge), #186/#189/#191/#198/#200 (other shifted orders), #73/#181 (collision obstacles). Primary role: mathematical research. Candidate prose proof; no Target, Result, graph, route, or status changes. The new delta is the exact odd-order Jacobi classification for the four-shift, including prime-power indices, and a primitive negative-character candidate of order at most sqrt(n)+2 for EVERY odd square n>=25. The band condition is not proved universally.

## 1. Exact classification for all odd indices

For odd r>1 set B_r=Phi_r(2). Write omega(r) for the number of distinct prime factors and let S(r)=1 if r is squarefree, 0 otherwise. Define T(r)=1 if r is a power of a single prime q with q=3 or 5 mod 8, and 0 otherwise. Then

    (51/B_r) = (-1)^(S(r)+T(r)),

where parentheses denote the Jacobi symbol. In particular the negative indices are precisely:
- primes q=1 or 7 mod 8;
- odd squarefree composite indices;
- prime powers q^a, a>=2, with q=3 or 5 mod 8.

Proof. The cyclotomic product B_r=prod_(d|r)(2^d-1)^mu(r/d) has factors prime to 3 and 17: d is odd, while ord_3(2)=2 and ord_17(2)=8. Each factor is 1 mod 3, and all except d=1 are -1 mod 4. Therefore B_r=1 mod 3 and B_r=(-1)^mu(r) mod 4 (the Mobius exponents sum to zero for r>1). Quadratic reciprocity gives (3/B_r)=(-1)^S(r).

For the other character, reciprocity gives (17/B_r)=(B_r/17). Direct inspection of d=1,3,5,7 mod 8 gives 2^d-1 = 1,7,14,8 mod 17 respectively, with signs +,-,-,+. This is exactly the quadratic character (2/d) for positive odd d, including d=1. Hence

    (17/B_r)=prod_(d|r,mu(r/d)!=0) (2/d).

If r=prod_i q_i^a_i, the contributing divisors have each exponent a_i or a_i-1. The sum of the exponents of q_i in their product is (2a_i-1)2^(omega(r)-1). This is even if omega(r)>=2, and odd otherwise. Multiplicativity of the supplementary Jacobi character (2/d) now yields (-1)^T(r). Multiplying both characters proves the classification. Inverses in the Mobius product cause no ambiguity, since all character values are nonzero signs.

## 2. Universal primitive candidate before admissibility

Let n=s^2 with odd s>=5. Exactly one of s-2,s+2 has residue 1 or 7 mod 8. Denote that integer by M; both are >1. Thus (2/M)=+1.

If M has a prime divisor q=1 or 7 mod 8, choose r=q. Otherwise every prime factor q of M is 3 or 5 mod 8, so the total number of prime factors counted with multiplicity is even and at least two. If a prime is repeated, choose r=q^2. Otherwise choose r=q_1 q_2 for two distinct prime factors. In all cases r|M, 1<r<=s+2, and section 1 gives (51/B_r)=-1.

All primes p|B_r have odd order ord_p(2)>1 dividing r, since B_r divides 2^r-1. In particular (2/p)=+1, hence p=1 or 7 mod 8. When r=q is prime, a nonprimitive p would have p=q and order dividing q-1 as well as q, hence order 1, impossible. In the other two cases all prime factors of r have residue 3 or 5 mod 8 and so cannot divide B_r at all. In each case p does not divide r, and separability of X^r-1 modulo p shows ord_p(2)=r. (Equivalently use the standard cyclotomic factorization and disjointness of factors when p does not divide r.)

The negative Jacobi product now implies that some prime p|B_r has odd valuation there and (51/p)=-1. It is primitive, p>=7, and n=s^2=4 mod r. Thus

    (2^n+1)/3 = 17/3 mod p,

a nonzero residue with character (51/p)=-1. This proves candidate existence for every odd square n>=25, with an explicit factorization-based selection of r dividing s-2 or s+2; no claim that factoring B_r is efficient. It extends #198's even-order nonsquarefree construction by an odd-order construction with an unconditional candidate for every such n. The candidates may overlap previous pools; no disjointness or new globally unresolved degree claim is made.

More generally, if any primitive odd-order prime p with (51/p)=-1 has r|n-4 or r|n+4, the seed has negative character: for the negative shift the seed is 17/48, whose ratio to 17/3 is the square 1/16. The finite scan below uses only s=+/-2 mod r, a sufficient subset of the positive shift, not all composite-index solutions of s^2=4 mod r.

## 3. Discriminant bridge and its exact limitation

Assume in addition 2p^e<=n<3p^e for some positive integer e. Put Q=p^e, F_n=1+sum_(j=1)^n X^j/j, G_n=F'_n=1+X+...+X^(n-1). The polynomial QF_n is p-integral and reduces to (X(X+2)/2)^Q. This follows by retaining precisely j=Q,2Q of maximal p-valuation; p>=7 ensures n<pQ. By multiplicativity of monic resultants, Res(G_n,X)=1 and Res(G_n,X+2)=G_n(-2)=(2^n+1)/3 for odd n. Consequently

    Res(G_n,QF_n) = 2^(-(n-1)) (2^n+1)/3 mod p.

Frobenius is the identity on the base field and no separability of G_n is needed. In particular the proof applies even if p divides s. The discriminant identity is D_n=n Q^(-(n-1)) Res(G_n,QF_n) for n=1 mod 4. Both external factors are rational squares for n=s^2 and the reduction of the resultant is a nonsquare unit. Thus D_n is not a square in Q_p, and in particular not in Q. For a Galois-group conclusion one still needs the published alternating containment and its formalization.

Admissibility is essential. At n=25, s=5, the selected order r=7 gives B_7=127, a prime with no admissible power. The only other nontrivial order dividing s-2 or s+2 is 3, with B_3=7 and positive (51/7). In fact the only second-band prime power p^e for p>=5 at n=25 is 11, and the seed vanishes modulo 11. This is not a counterexample to Yamamura. It rules out converting the universal primitive-candidate theorem directly into a universal second-band witness theorem. Also, r<=s+2 does not give a useful bound on the prime p, which can be exponentially large in r. The prior density and finite-range results cannot substitute for pointwise admissibility.

## 4. Exact replay

    python3 Yamamura/Research/check_odd_order_four_shift.py

Python 3.13.5 / SymPy 1.14.0. Local exact replay PASS (2.06 s, 132076 KiB): 250 integer cyclotomic/Jacobi controls for odd r=3..501; 9999 selected-index controls for odd s=5..20001; exact modular scan of every p<=200000 and every admissible power for the stated negative-index and root-congruence conditions. 1153 witness triples for 1024 distinct roots; 162 hard-third-quarter roots; seven ramified triples; 130 roots hit by the particular selected-index rule. Examples in the hard dyadic quarter (s,n,p,e,r,seed residue):

    (943, 889249, 71, 3, 35, 53)
    (115, 13225, 73, 2, 9, 30)
    (15055, 226653025, 479, 3, 239, 325)

These are modular checks of the new sufficient criteria, not new total finite coverage compared with #195. The finite tests do not prove the universal assertions; their proofs are above.

## 5. Handoff

Lean/lake/elan are absent from PATH; git ls-remote failed DNS (Could not resolve host: github.com). Lean 4.36, cache, repository unit tests and verifier NOT RUN. No formal or linked status promoted. First formal goal: prove the exact 17-character identity for odd d from four residue classes modulo 8, and the Mobius exponent-product parity, followed by the primitive-order extraction and the #151 second-band bridge. Next commands from a pinned fresh checkout:

    python3 Yamamura/Research/check_odd_order_four_shift.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining core obligation is a pointwise admissible prime or a complementary global squareclass obstruction for arbitrary hard odd-square degrees. The new route supplies a guaranteed small ORDER, not a guaranteed small PRIME; a promising next question is whether all primes of the three selected index types can be forced outside every useful prime-power band simultaneously across all alternative factors of s-2 and s+2, or whether combining their full signed prime-factor products with higher bands eliminates that escape. No complete proof or refutation claimed.
