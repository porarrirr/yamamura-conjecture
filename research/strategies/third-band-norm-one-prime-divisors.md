# Third-band norm-one prime-divisor certificates

Role: mathematical research; target/exploration, #1. Related #93, #174, #202, #203 (third-band resultant and degree-dependent transfer). This is a new sufficient criterion, not pointwise coverage. No change to the fixed target or proof graph.

## Exact squareclass

Let p be a prime outside {2,3,11,13}, n odd, and r=ord_p(3) odd with r|n. Let u=3^((r+1)/2) in F_p; then u²=3 and u^n=1. In a splitting field write alpha,beta for the roots of 2X²+3X+6. Set w=alpha/u; its inverse is beta/u, and t=w+w^(-1)=-3/(2u). In the split case w belongs to F_p^*; in the inert case w^p=w^(-1). Let o be its exact order. It divides p-(-39/p), and o>1 (t=2 would imply p|39).

Define T_0=2,T_1=t,T_(j+1)=t T_j-T_(j-1). Thus T_j=w^j+w^(-j). If n=2k+1, set S=1+sum_{i=1}^k T_i. The geometric sum identity w^k (w-1)S=w^n-1 gives the exact relation
    2-T_n=(2-t) S².
In particular S belongs to F_p, and the relation retains zeros. Since alpha^n=w^n, beta^n=w^(-n), the resultant R_n=Res(G_n,2X²+3X+6) is
    R_n = 2^n (2-T_n)/11
        = 2^(n-1) (4u+3)/(11u) * S².
Here G_n=1+X+...+X^(n-1); use Q(1)=11 and the product of geometric sums at the two roots. Consequently R_n=0 iff o|n; otherwise its Legendre symbol is (11(4u+3)/p), since u is itself a square (odd order), and n is odd. This works also when p|n: no assertion of separability of G_n is needed. If n is an odd square and 3p^e<=n<4p^e, e>=1, H_3=XQ/6 and the p-cleared polynomial reduces to H_3^(p^e). By the standard discriminant identity, disc(F_n) differs from Res(G_n,p^e F_n) by the rational square n/(p^(e(n-1))) (n=1 mod4). Its reduction has the same squareclass as R_n, even for ramified p|n. Thus a negative symbol and o not dividing n suffice for the actual rational discriminant, with the band condition explicit.

For every fixed (r,p) of negative sign and even o, *all* odd multiples of r in band three have the nonsquare unit; for an odd square root s, it suffices r|s. More generally if o does not divide r², all odd s congruent to r modulo lcm(2,r,o) work whenever the band holds. For every sufficiently large exponent e the root interval [sqrt(3p^e),sqrt(4p^e)) contains a member of this progression. Infinitely many such intervals overlap the hard dyadic quarter [3*2^j/2,7*2^j/4) in a fixed positive relative length: e log_2(p) is dense modulo 1 because p is odd, and there is an open set of phases with overlap. The progression step is fixed while the root overlap length tends to infinity. In particular every inert primitive prime of odd prime order r>3 with negative sign gives infinite square families: o|p+1, p=1 mod r, hence gcd(o,r)=1.

## Deterministic cyclotomic candidates (new)

For odd d coprime to 15 put P_d=(3^d-1)/2, v=3^((d-1)/2), A=4v+1. The Jacobi symbol J_d=(11(4*3^((d+1)/2)+3)/P_d) equals (P_d/11), with J_1=1. Proof: P_d=1 mod4 and 1 mod3, so (3/P_d)=1. A=5 mod8 and A=1 mod4. Since 32 P_d=16(3v²-1)=-13 mod A, reciprocity gives (A/P_d)=(P_d/A)=(-13/A)(32/A)=-(A/13). For d=1 or 5 mod6, A=5 or 11 mod13 respectively, both nonresidues, giving +1. Also (11/P_d)=(P_d/11). The five residue cases mod5 (3 has order 5 mod11) show J_d=-1 iff d=3 or 4 mod5. All denominators and numerators are coprime: 3,11,13 cannot divide P_d (except the trivial denominator 1), and the congruence handles A.

For odd r>1 coprime to 15, use the factorization P_r=prod_{d|r,d>1} Phi_d(3). For d|r, 3^((r+1)/2)=3^((d+1)/2) mod P_d, so Möbius inversion yields
    (11(4*3^((r+1)/2)+3)/Phi_r(3)) = prod_{d|r} J_d^mu(r/d).
Write r=prod q_i^a_i. The sign is exactly negative in the following cases:
* one distinct prime q: membership of q^a and q^(a-1) in {3,4} modulo 5 differs;
* two distinct primes: both q_i=2 or 3 mod5, regardless of exponents.
It is positive otherwise. Proof: identify (Z/5Z)^* with exponents j modulo4 of 2. The negative indicator is f(j)=floor(j/2) mod2. A difference by 0 vanishes, by 2 is the constant 1, and by an odd shift is j mod2 plus a constant. Two odd differences produce 1 and any third difference vanishes.

Primitive correction: for an odd prime p dividing Phi_r(3), either ord_p(3)=r or r=ord_p(3)*p^a (a>=1), and in the latter case its valuation is exactly one by LTE. In the latter case p is the largest prime divisor of r, since ord_p(3)|p-1. Hence at most one nonprimitive prime occurs. For prime-power r=q^a there is none (ord_q(3)=1 would imply q|2). Therefore every q^a of negative sign has an odd-valuation primitive factor p with the negative third-band character; for mixed indices the same conclusion holds if the unique possible nonprimitive factor is absent or its sign is positive. In particular every prime r=3 or 4 mod5, r>5, guarantees such a candidate. This does NOT guarantee its size or the band's admissibility for a prescribed degree. The odd-order candidates are not an unconditional nonsingularity guarantee either.

## Concrete hard-quarter certificates

Each row gives r,p,o,n,e and R_n mod p. These are exact, independent Lucas-matrix/trace computations; all n are odd squares, all satisfy the band and hard-quarter inequalities.
|r|p|o|n|e|R_n|
|---:|---:|---:|---:|---:|---:|
|23|47|46|806844025|5|26|
|19|1597|799|12887925625|3|333|
|13|797161|398580|3171961|1|125313|
|17|1871|468|12623809|2|1114|
|27|433|432|105483997089|4|403|
|19|1597|799|31166318284942801|5|0|

First five nonzero entries are nonresidues. Last entry is a genuine negative control: despite the negative constant and exact third-band admissibility, the order divides n, so R_n=0. Not a counterexample to the conjecture. No claim of new finite coverage relative to all other drafts.

## Replay and handoff

Local Python/SymPy replay passed 107 Jacobi pairs (all odd r<=401 coprime to 15), 540 trace/squareclass comparisons at primes p<600 with odd ord_p(3), 77 zeros, 24 exact integer resultant comparisons for n<=90, six hard-quarter certificates. Standalone Lean 4.36/Lake/Elan unavailable; Lean, cache, project tests, verifier NOT RUN. The companion Lean candidate isolates elementary reciprocal-pair factorization; first unresolved formal goal: derive the centered geometric sum in the base field, then connect to #203 and #202. Replay:
    python3 Yamamura/Research/check_third_band_norm_one.py
    lake exe cache get
    lake env lean Yamamura/Research/ThirdBandNormOne.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Main remaining obligation is degree-adaptive admissible nonresidue/odd-valuation selection for every remaining square degree; this theorem is a complementary third-band pool, not a full proof. All claims remain candidates pending Lean and independent review.
