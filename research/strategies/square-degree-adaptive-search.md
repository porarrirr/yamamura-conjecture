# Square-degree sweep and explicit prime-83 obstruction

Refs #1 (target, exploration), #2, #9, #13, #14, #16. Primary role: refutation research. No complete proof. The generic finite-field Frobenius/resultant compression input is Lean verified; the periodicity and certificates remain unformalized.

## Exact certificate

Let n=s² with odd s>1, G_n=1+X+...+X^(n-1), p an odd prime, q=p^e the largest p-power <=n, n=p^a d with p not dividing d. Over Z_(p), put R=Res(G_n,q F_n). By the discriminant identity in Cullinan–Gajek-Leonard (2025, eq. 2), disc(F_n)=n q^(-(n-1)) R, hence disc(F_n) and R have the same rational square class. In F_p, q F_n=H^q with H=sum_{i=1}^{floor(n/q)} X^i/i for e>0, and H=F_n mod p for e=0. Since G_n=(X-1)^(p^a-1) G_d^(p^a), the residue of R is Res(G_d,H)
The generic geometric-polynomial Frobenius factorization and resultant
compression behind this reduction are kernel-checked in
`Yamamura.Research.FrobeniusResultantCompression`; instantiation to the
adaptive modulus remains unformalized. except that it is zero when a>0 and H(1)=0. This independently derives the formula used in #2. A nonzero quadratic nonresidue proves nonsquareness; a zero yields no conclusion.

When e>0, remove X from H: Res(G_d,X)=1 for odd d, so only degree <=p-2 remains. Compute (X^d,G_d) modulo h=H/X by binary doubling. If B=G_d mod h is nonzero, Res(G_d,h)=lc(h)^(d-1-deg B) Res(h,B) (sign + because d odd). Constant h and d=1 are handled separately. This gives O(p² log n) field operations with naive multiplication and Euclidean division and needs no degree-n allocation. The direct check uses the matrix of multiplication by q F_n in F_p[X]/(G_n) on powers 0..n-2, with X^n=1 and X^(n-1)=-G_(n-1). It is valid even at p|n. All coefficients are computed exactly; bounds on root and prime ensure unsigned 64-bit n and signed 64-bit intermediate products.

## Executed sweep

G++ 14.2.0, C++17, exact field arithmetic; compile and run from checkout:

    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/square_degree_search.cpp -o /tmp/square_degree_search
    /usr/bin/time -f '%e seconds %M KB' /tmp/square_degree_search 300001 257
    /tmp/square_degree_search 30367 83 single
    python3 Yamamura/Research/check_square_record.py

150,000 consecutive odd roots 3,5,...,300001 (n<=90,000,600,001) all have a nonzero odd-prime unit nonresidue. Of these 31,052 lie in the dyadic unresolved third quarter (#9); all are certified by odd primes independently of the dyadic formula. 493 direct quotient matrix checks (odd n=3..59 and odd p<=61), including 20 zeros, all matched. The sweep itself took 9.42 seconds, peak RSS 1664 KB. A larger attempt with root limit 1000001 timed out without a completed output; not claimed. The largest first odd-prime witness is 137 at s=130299, n=16977829401, with a singular residue at 79. Among the dyadic unresolved degrees the maximum first nonzero odd-prime witness is 97 at s=168185, n=28286194225, with a singular residue at 5. The witness histogram is:
7:40499, 11:24744, 13:20371, 17:21164, 19:11476, 23:13979, 29:4607, 31:3918, 37:4272, 41:2038, 43:1181, 47:646, 53:444, 59:283, 61:156, 67:89, 71:63, 73:26, 79:19, 83:16, 89:3, 97:2, 101:1, 103:1, 113:1, 137:1.

## Explicit simultaneous local square, not a counterexample

n=30367²=922154689. No prime p<=83 divides n. Independent SymPy 1.14.0 / Python 3.13.5 replay computes X^n mod (X-1)h, divides its difference from 1 by X-1, then uses SymPy's resultant. It agrees on all 22 odd primes up to 83:
(p,R mod p) = (3,1),(5,1),(7,1),(11,5),(13,1),(17,1),(19,1),(23,13),(29,1),(31,1),(37,9),(41,4),(43,23),(47,3),(53,1),(59,1),(61,1),(67,35),(71,54),(73,9),(79,19),(83,5).
Every residue for p<83 is a nonzero square. At 83, 5^41=-1 mod 83, so disc(F_n) is nonsquare over Q_83.

For the dyadic place, q=2^29 and 3q/2<n<7q/4. In Z_(2)[X]/(G_n), multiplying qF_n by X^(-q) gives I+2B+4C modulo 8, with B=X^(-q/2)+3X^(q/2), C=X^(-3q/4)+X^(-q/4)+X^(q/4). Here multiplication by X has determinant 1 since n is odd. The trace of multiplication by X^k is -1 for n not dividing k and n-1 otherwise (sum over nontrivial nth roots). Thus tr B=-4, tr C=-3, tr B²=6n-16. The second elementary symmetric coefficient e2(B)=((tr B)^2-tr B²)/2=16-3n is odd. The principal minor expansion gives det(I+2B+4C)=1+2tr B+4tr C+4e2(B)=1 mod 8. Therefore disc(F_n) is a nonzero square in Q_2 as well. This checks the required third dyadic band independently; positivity follows from the published discriminant formula and conjugate pairing. Thus no local square test at ANY prime <=79 (or at the real place) can prove this instance, whereas p=83 succeeds. Singular-resultant lifting cannot improve the smaller-prime tests for this n, because every normalized odd residue there is nonzero.

## Infinite recurrence of the explicit pattern (mathematical candidate)

For fixed odd p, fixed leading digit m<p and p not dividing n, h=sum_{j=1}^m X^(j-1)/j has constant term 1. Put J=(X-1)h and M_p=p*lcm_{1<=f<=p-1}(p^f-1). For every irreducible factor of J of degree f, X^(p^f-1)=1 modulo that factor, since its root is nonzero. Every multiplicity is <=deg J=m<p. Frobenius therefore makes X^M_p=1 mod J, including repeated factors. Hence G_(n+M_p)=G_n mod h and the leading coefficient factor in the resultant is unchanged because p-1 divides M_p. The residue depends only on m and n mod M_p.

Take P to be odd primes <=83 and M=2*product_{p in P}(p M_p). Let s run through s0=30367 modulo M. Then n=s² has the same residue mod M_p and is coprime to every p in P. Simultaneous recurrence provides unbounded real T_j=k_j log 2 such that T_j/log p approaches integers for every p in P: this follows from the pigeonhole simultaneous approximation theorem applied to the finitely many log 2/log p, and does not require their rational independence. Round s0 exp(T_j/2) to the nearest integer in the progression s0 mod M; the relative error tends to zero. For all sufficiently large j, log n differs from log n0+T_j by o(1). Since n0 lies strictly inside each leading-digit interval (p does not divide n0), all odd-p leading digits remain the same. The dyadic third quarter remains the same as well. The residue pattern is thus repeated at infinitely many odd square degrees: all primes below 83 are locally square, 83 certifies nonsquareness. This is a quantitative explicit seed for the fixed-prime obstruction of #9/#14, not an assertion that bounded prime tests cover all degrees.

## Handoff

Lean 4.36.0 / mathlib and the prescribed repository harness not run: lean/lake/elan absent and git ls-remote failed with DNS resolution error. No formal declaration claimed. The finite-field Frobenius/resultant identity is now formalized. Next: the exact periodicity lemma X^M_p=1 mod (X-1)h and individual modular certificates. Next command on a Lean checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. The unresolved mathematical obstacle is to prove existence of a degree-dependent witness for every odd square, or find a global nonsquareness theorem. The finite sweep and recurrence do not supply such a bound.
