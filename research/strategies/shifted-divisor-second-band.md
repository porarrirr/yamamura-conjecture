# Shifted-divisor second-band candidates

Refs #1 (target, exploration), #2/#92/#151 (second-band transfer), #4/#168 (dyadic band), #170, #177 (plus-one cyclotomic candidates), #68 (near-half variable witnesses). Primary role: mathematical research. No change to the target, graph or active route. The following is a prose proof candidate, not kernel verified. It expands the scope comment on #1 from n-2 to n±2 and n±3.

## 1. Local transfer, including ramification

Let n=s^2 with s odd, n>1, p>=5 prime, q=p^e (e>=1), and 2q<=n<3q. Let G_n=1+X+...+X^(n-1), F_n=1+sum_{j=1}^n X^j/j and D_n=disc(F_n). In Z_(p)[X], qF_n is integral. Its reduction is (X+X^2/2)^q: the only j with v_p(j)=e are q and 2q, and all other coefficients (including the constant) vanish. Because n is an odd square, D_n=n Res(G_n,F_n), and q^(n-1)D_n/n=Res(G_n,qF_n). The factor n/q^(n-1) is a rational square even when p divides n.

Resultant reduction, multiplicativity, and G_n(-2)=(2^n+1)/3 give the exact identity modulo p
R=Res(G_n,qF_n)=2^(-q(n-1))*((2^n+1)/3)^q.
Indeed Res(G_n,X)=1 and Res(G_n,X+2)=G_n(-2) since n-1 is even. This holds with multiplicities even when p|n. Thus if C=(2^n+1)/3 is a nonzero nonsquare in F_p, D_n is a rational nonsquare: a p-integral rational square must reduce to a square, and the other factors preserve its squareclass.

The new sufficient sign conditions, always with the band restriction, are:
* 2^(n-2)=-1 and (-1/p)=-1: C=-1.
* 2^(n-2)=1 or 2^(n+2)=1 and (15/p)=-1: C=5/3 or 5/12, both squareclass 15.
* 2^(n-3)=1 and (3/p)=-1: C=3.
* 2^(n+3)=1, ord_p(2) odd, and (3/p)=-1: C=3/8, squareclass 3 because 2 is a square at odd-order primes.

The last condition needs odd order (or separately (2/p)=+1). The first condition forces even order with v2(ord_p(2))=1, hence p=3 mod8 when (-1/p)=-1. The earlier #177 sign is 2^(n+1)=1, p=3 mod8, giving C=1/2. The construction below guarantees primes with these signs BEFORE imposing the band.

## 2. Cyclotomic signs

For an odd squarefree r>1 put N_r=Phi_r(2), M_r=Phi_(2r)(2). Mobius inversion gives products of 2^d-1 and 2^d+1 respectively, with exponent mu(r/d) for d|r. All factors are odd. Modulo 12 the minus factors are 7 except d=1, which is 1; modulo 8 the plus factors are 1 except d=1, which is 3. Consequently N_r=7 mod12 and M_r=3 mod8. Quadratic reciprocity gives (3/N_r)=-1 and (-1/M_r)=-1, using Jacobi notation.

For (5/N_r) use (5/N_r)=(N_r/5). The factor 2^d-1 is 1 modulo 5 for d=1 mod4, 2 for d=3 mod4; its character is respectively +1,-1. The number of divisors d=3 mod4 is zero if no prime factor of r is 3 mod4, otherwise 2^(omega(r)-1). Therefore
(15/N_r)=-1 if r is composite or r=1 mod4, and +1 for a prime r=3 mod4.

For M_r, r!=3, LTE gives v3(2^d+1)=1+v3(d), and its 3-free unit is d/3^v3(d) modulo 3. To see the unit assertion: start with 2+1=3; for A=-1 mod3 the factor A^2-A+1 is 3 mod9, so each cubing introduces exactly one 3 with unit 1. Raising A=2^(3^a) to an odd t coprime to 3 introduces the factor (A^t+1)/(A+1)=t mod3. In the Mobius product the total 3-valuation vanishes for r!=3, and the unit product is r mod3 for prime r!=3, 1 for composite squarefree r (each prime other than 3 has total exponent zero). Since M_r=3 mod4, reciprocity gives
(3/M_r)=-1 if r is composite or r is prime 1 mod3, and +1 for prime r=2 mod3. The case r=3 has M_3=3 and is excluded.

## 3. Deterministic prime pools

Use the elementary cyclotomic order fact: if p divides Phi_m(2) and p does not divide m, then ord_p(2)=m (separability of X^m-1 mod p). For squarefree odd r and p dividing N_r, either ord_p(2)=r or r=p*ord_p(2). For the latter use Phi_(pt)(X)=Phi_t(X^p)/Phi_t(X) for p not dividing t, reducing to Phi_t(X)^(p-1) mod p. This also shows a fixed p can occur in at most two such squarefree N_r. In all cases ord_p(2)>1; no p=3 or 5 divides N_r since the order would be even.

A. For every squarefree r>1 dividing n-2 there is p=3 mod8 of exact order 2r dividing M_r to odd valuation. All prime factors of M_r have even order with v2(order)=1 because M_r divides 2^r+1. They must be 1 or 3 mod8: 5 mod8 would force v2(order)=v2(p-1)=2 by (2/p)=-1; 7 mod8 would force odd order by (2/p)=+1. Since M_r=3 mod8, at least one p=3 mod8 occurs to odd valuation. Such p cannot divide r, since every prime l|n-2 satisfies s^2=2 mod l and hence (2/l)=+1. Thus it is primitive, p!=3. As n-2 is odd and divisible by r, n-2=r mod2r, so 2^(n-2)=-1. Distinct r give distinct p.

B. For every squarefree r>1 dividing either n-2 or n+2, if r is composite or prime 1 mod4, N_r has a prime factor p with (15/p)=-1 occurring to odd valuation. Its odd order divides r, so the corresponding shift ±2 gives a negative C. This prime need not be primitive. For each shift, if there are T eligible divisors, at least max(ceil(T/2), T-omega(n±2)) distinct primes exist: one can choose one per divisor, each repeated prime can occur at most twice, and a repeat requires p dividing the shifted integer. The minus and plus pools are disjoint because gcd(n-2,n+2)=1 for odd n, and ord_p(2)>1.

C. For every squarefree r>1 dividing (n-3)/2, N_r has a factor p with (3/p)=-1 to odd valuation. It cannot divide r: p!=3, and p|r would imply s^2=3 mod p. Hence its order is exactly r and the primes are distinct across r. This gives 2^omega((n-3)/2)-1 odd-order candidates for every odd square n>=9. There is no assumption on primality of s.

D. For every such r that is composite or prime 1 mod3, M_r has a factor p with (3/p)=-1 to odd valuation. It is not 3 (the eligible M_r is 3-free) and cannot divide r by the same square congruence. Hence exact order 2r, distinct for distinct r. Since n-3 is even, 2r divides n-3, and the third sign condition applies. This supplies a second pool disjoint from C and from A.

E. For every odd squarefree r>1 dividing n+3, N_r has a prime with (3/p)=-1 to odd valuation, of odd order dividing r, giving the fourth sign condition. This may be imprimitive, so the same at-most-two multiplicity bound as B applies.

Disjointness: the three primitive pools A,C,D are pairwise disjoint (order parity, and gcd(n-2,n-3)=1). They are disjoint from the #177 plus-one primitive pool: the relevant odd indices divide respectively n-2, (n-3)/2 and (n+1)/2; gcd of the first and last divides 3, which does not divide n-2 for square n, while gcd of the last two divides 2. In particular, writing a=omega(n-2), b=omega((n-3)/2), and j for the number of prime factors of (n-3)/2 which are 3 or 2 mod3, the three NEW primitive pools alone contain at least
(2^a-1) + (2^b-1) + (2^b-1-j)
distinct prime candidates. The odd-order B pools are disjoint from C and E: same-sign shifted differences are 1 and opposite-sign differences 5, and n square cannot equal 2 or 3 mod5. C and E may share only p=7 (order 3). B and E are disjoint from the even-order pools. These counts concern signs, NOT admissibility.

## 4. Exact controls and remaining obstruction

Replay: python3 Yamamura/Research/check_shifted_divisor_band.py 1001 301
Local Python 3.13.5 / SymPy 1.14.0, wall 11.49 s, peak RSS 130736 KiB. 122 odd squarefree r<=301 exact pairs of cyclotomic values; 32 pairs fully factored (both <=65 bits), 23 negative-15 cases, 1 imprimitive control, 6 primitive minus-two cases. 4 independent full modular resultant controls for small witness degrees and 120 further direct full modular resultant checks (including singular and ramified degrees). The finite scan exhausts p>=5 and powers q in the band for all 500 odd roots 3<=s<=1001. The scan includes the relaxed classes with nonsquarefree orders too, not just the guaranteed squarefree pools. New classes hit 212 roots, old plus-one sign 70, overlap 28, union 254; 184 newly hit relative to that sign alone. Of 121 roots in the hard third dyadic quarter, new union hits 44, plus-one 19, combined 57, new-only 38. Counts are labelled; one pair can receive more than one label (e.g. order 3). This is NOT new total finite conjecture coverage beyond #52 or other broad sieves.

Hard-quarter examples not hit by the relaxed plus-one class: n=6241, p=2203, e=1, ord=734 (A, r=367); n=12769, p=73, e=2, ord=9 (relaxed B, plus-two); n=50625, p=23011, e=1, ord=4602 (D, r=2301); n=100489, p=37537, e=1, ord=391 (relaxed B, minus-two); n=6561, p=7, e=4, ord=3 (C and E).

Admissibility is not automatic: at n=25 the only possible second-band prime power for p>=5 is p=11,e=1, with 2^25=-1 mod11, so C=0. All seven relaxed sign labels (six new and one old) miss it, even though other routes prove the target there. More generally r with 2r+1>n/2 cannot produce an admissible exact-order r or 2r prime, since r odd implies 2r|p-1. The count above does not force any member below this threshold, much less into one of the prime-power bands. A complete proof still needs degree-adaptive admissibility or another route for the remaining square degrees; general nonsquare degrees also need pointwise coverage or an independent argument.

Lean/cache/repository tests/verifier NOT RUN: lean/lake/elan absent, git DNS lookup failed in local execution. The Lean candidate covers elementary field sign reductions, not the number-theoretic prime existence or resultant bridge. First unresolved formal goal: Mobius cyclotomic residue identities N_r=7 mod12 and M_r=3 mod8, then Jacobi reciprocity and primitive order, then connect the exact second-band reduction (#151). Next: lake exe cache get; lake env lean Yamamura/Research/ShiftedDivisorBand.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py. No formal graph edges claimed.
