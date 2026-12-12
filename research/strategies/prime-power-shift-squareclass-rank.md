# Independent second-band characters from all odd prime-power shifts

Refs #1 (target/exploration), #2, #63, #72. Primary role: mathematical research; finite-field cyclotomic factor degree/order is Lean verified, while private-prime and rank arguments are not. Candidate prose proof, not Lean-verified. No change to Target, graph, or active route. Unlike #63 (distinct prime shifts), the shifts here can be nested powers of one fixed prime.

## 1. Exact primitive odd valuations in the cyclotomic layers

Let q be any odd prime, a>=1, x=2^(q^(a-1)), and

    B_(q,a) = Phi_(q^a)(-2) = Phi_(2q^a)(2) = (x^q+1)/(x+1).

For every (q,a) other than (3,1), there is a prime l with odd valuation in B_(q,a) and ord_l(2)=2q^a. In particular l>=2q^a+1. Such a prime cannot divide B_(r,b) for any other odd-prime-power index (r,b), even if q=r. The exception B_(3,1)=3 has no prime of order 6.

**Square-root gap, q>=5.** For a=1, B_(q,1)=3 mod 8. For a>=2, let m=(q-1)/2 and c_j=(-1)^j binom(2j,j)/4^j. Define

    P = sum_(j=0)^m c_j x^(m-j).

Since x is a power of 2 with exponent q^(a-1)>=q, each term j<m is an integer: its possible denominator divides 2^(2j). The last coefficient satisfies 0<|c_m|<1, and its distance to the nearest integer is at least 4^(-m). Thus P has distance at least 4^(-m) from every integer. But

    sqrt(B_(q,a)) = x^m (1+1/x)^(-1/2) sqrt(1+x^(-q)).

The alternating binomial series for (1+1/x)^(-1/2), truncated after term m, has scaled remainder at most |c_(m+1)|/x < 1/x: the positive magnitudes strictly decrease for 0<1/x<1. Also sqrt(1+u)-1 <= u/2 for u>=0, so the extra factor sqrt(1+x^(-q)) contributes at most x^(m-q)/2. The combined error is strictly less than 2/x <= 2^(1-q)=4^(-m). Hence sqrt(B) cannot be an integer. Positivity and integrality then imply some prime occurs to odd valuation.

**Exceptional index prime.** Put u=-2. For any prime l dividing B_(q,a), l is odd and u^(q^a)=1 modulo l by the telescoping identity. If u^(q^(a-1))=1 modulo l, the geometric sum is q modulo l, forcing l=q. Otherwise its order is exactly q^a. Since u has odd order, 2=-u has exact order 2q^a. If l=q, Fermat gives u=1 modulo q, so q=3. (Equivalently the reduction of the geometric sum is (u^(q^(a-1))-1)^(q-1).) Thus all prime factors for q>=5 are private. When q=3, x=-1 mod 3 and B=x^2-x+1=3(1-3t+3t^2) for x=-1+3t, so v_3(B)=1. For a>=2, x is divisible by 8 and B/3=3 mod 8. This cofactor is nonsquare and coprime to 3, giving the required private odd-valuation prime. This also proves the assertions for different indices, since a fixed prime has a unique multiplicative order.

Note: the above Fermat step for l=q means that the order of u divides both q^a and q-1, hence is 1; it does not assume u=1 for arbitrary q.

## 2. Infinite rank on nested prime-power shifts

For an odd prime q and k>=1 define

    C_(q,k) = (2^(q^(2k))+1)/3 = product_(a=1)^(2k) B_(q,a).

The equality follows by telescoping, starting with 2+1=3. Take any finite nonempty subset S of distinct pairs (q,k). Select one q occurring in S and its largest selected k. The private prime of B_(q,2k) from section 1 divides C_(q,k) to odd valuation and does not divide any other selected C. Hence the product over S is nonsquare. This proves that ALL C_(q,k), for all odd primes q and k>=1, are jointly independent in Q*/Q*^2. In particular the single fixed sequence C_(3,k) already has unbounded rank; pairwise coprimality of the C's is neither true nor needed.

For any K distinct pairs, the associated K quadratic Dirichlet characters on units modulo a common conductor are independent: every nonempty product corresponds to a nonsquare positive integer. The image of the character map onto {+1,-1}^K is the full group (otherwise there is a nontrivial annihilating character). Each sign word occurs on the same number of residue classes. By the PNT in fixed arithmetic progressions, outside the finite set of primes dividing twice the product of the C's, every sign word has relative prime density 2^(-K). No uniformity in K or conductor is used.

## 3. Exact shifted-square witnesses and recurrence of sign words

For any fixed odd prime q, k>=1, put d=q^k. For any prime p>=5 and j>=1 let t=p^(2j), s=(3t+2d-3)/2 and n=s^2. If t>=3(2d-3), then 2t^2<=n<3t^2 (indeed 3/2 <= s/t <= 5/3), and s is odd because t=1 mod 8. Also t-1 divisible by 2(p-1), so s=d mod (p-1).

The #63 local transfer uses only d odd, not prime: let Q=t^2 and A=Q F_n. Its p-integral reduction is H_2(X)^Q, H_2=X+X^2/2. With G_n=F_n'=1+...+X^(n-1),

    Res(G_n,A) = Res(G_n,H_2) = 2^(-(n-1)) (2^n+1)/3 mod p.

Here resultant multiplicativity and Frobenius work even if p divides n. The rational discriminant is n Q^(-(n-1)) Res(G_n,A), with both prefactors squares and the sign positive. For nonzero C_(q,k) mod p this gives its local square class. Thus a negative sign chi_k(p)=(C_(q,k)/p) certifies all sufficiently large j, by the published alternating containment (not yet formalized). For any fixed p,q,k satisfying that sign condition, irrationality of log_2(p) also gives infinitely many such n in the difficult third dyadic quarter (as in #63).

Stronger recurrence: fix q and a fixed integer R>=1. For a relative density-one set of primes p, EVERY prescribed sign word of length R occurs infinitely often as consecutive values of chi_k(p), k>=1. Proof for one word w: choose K0>=1 and J disjoint consecutive blocks of length R with indices >=K0. Independence from section 2 gives exact prime density (1-2^(-R))^J for missing w in these blocks, excluding a finite set. If v_q(p-1)<=2K0, then q^(2k) modulo p-1 is purely periodic for k>=K0: modulo q^v it is zero, and modulo the coprime factor it is a unit power. Since chi_k depends only on q^(2k) mod p-1, every occurrence in the blocks recurs infinitely often. The primes with v_q(p-1)>2K0 have relative density 1/phi(q^(2K0+1)). Hence the upper relative density of primes with only finitely many occurrences of w is bounded by

    (1-2^(-R))^J + 1/phi(q^(2K0+1)).

Let J and then K0 grow. This is zero, and a finite union over the 2^R words proves the claim. In particular R=1 gives infinitely many distinct prime-power shifts at almost every prime p, even when q=3 is fixed. This is a prime-density theorem with fixed R, NOT a claim that one prime realizes every word of arbitrarily large length (its sequence is eventually periodic), nor a density theorem about arbitrary square degrees.

## 4. Verification and handoff

Executed Python 3.13.5, standard library only:

    python3 Yamamura/Research/prime_power_shift_rank.py

30 exact integer layers (q<=31 odd prime, a=1..3), 20 rational gap inequalities, 435 pairwise private-cofactor gcds, 15 exact prime-order checks after trial factorization of small layers, 20 exact telescoping controls (k=1,2), 3320 eventual-periodicity sign comparisons (q=3,5,7,11; p<=1000), and 31 independently computed full normalized modular resultants (odd roots 3..23, primes <=100, second band), all passed. Wall 1.02s, peak RSS 96908 KB. Initial replay caught an extra erroneous division by 3 in the telescoping assertion; corrected to product = C and reran successfully. The finite tests are not an inference of the unbounded claims.

Lean/lake/elan absent; git ls-remote failed DNS. Lean 4.36.0, cache, repository unit tests, and verify.py NOT RUN. First formal goal: prove the exact order lemma for an odd prime dividing a geometric sum of prime length in ZMod l, then private-cofactor coprimality and rank. The square-root approximation can alternatively be encoded as strict rational inequalities around consecutive integers, using the binomial recurrence; formal analytic PNT and the discriminant linkage remain separate obligations. Next commands on a Lean-equipped checkout:

    lake exe cache get
    python3 Yamamura/Research/prime_power_shift_rank.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Limitation: the private prime is a divisor of the auxiliary integer C_(q,k), not a local nonsquare-unit witness at the original degree q^(2k). The density proof varies the constructed degrees after choosing p; it does not select a witness for each prescribed n. It cannot replace the unresolved pointwise obligation; #73 shows that actual critical norm factors can cancel. No complete solution, no formal or linked graph declaration, no claim of literature priority.
