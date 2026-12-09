# Exact odd-order two-shift characters, including repeated orders

Refs #1 (target/exploration), #151, #186, #191, #198, #200, #201. Primary role: mathematical research. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541569401. Candidate prose proof, not Lean-verified. No Target, Result, graph or route edits.

## 1. Exact Jacobi identity for every odd index

Let r>1 be odd and B_r=Phi_r(2). Write S(r)=1 if r is squarefree and 0 otherwise; T(r)=1 if r=q^a for a prime q=3 mod 4 and a>=1, and 0 otherwise. Then

    gcd(B_r,15)=1,
    Jacobi(15,B_r)=(-1)^(S(r)+T(r)).

Proof. By the cyclotomic product formula B_r=product_(d|r)(2^d-1)^mu(r/d). For odd d, 2^d-1 is 1 mod 3 and is nonzero mod 5, so all these integer factors are units at 3 and 5. Every d>1 has 2^d-1=-1 mod 4; the d=1 term is 1. Since sum_(d|r) mu(r/d)=0, B_r=(-1)^mu(r) mod 4. In particular Jacobi(3,B_r)=(-1)^S(r) by quadratic reciprocity, since B_r=1 mod 3.

For odd d, ( (2^d-1)/5 )=+1 if d=1 mod 4 and -1 if d=3 mod 4. Thus by reciprocity (5/B_r)=product_(d|r,mu(r/d)!=0) (-1)^((d-1)/2). The sign is the Dirichlet character modulo 4 evaluated on the product of all d in that support. If r=product q_i^a_i has w distinct prime factors, these divisors have exponent a_i or a_i-1 independently. For w>=2 the total exponent of each q_i is (2a_i-1)*2^(w-1), even. For w=1 the exponent is 2a_1-1, odd. Hence (5/B_r)=(-1)^T(r), and multiplication proves the formula.

Call r eligible if S(r)!=T(r). Exactly the following orders are eligible: squarefree composite r, primes r=1 mod 4, and prime powers r=q^a with q=3 mod 4 and a>=2.

## 2. Primitive primes, exact correction, and uniform existence for composite shifts

Let n=s^2>1 with s odd and let r>1 be an odd divisor of either n-2 or n+2. Every prime p|B_r is odd and p!=3,5, and ord_p(2) divides r. Hence 2 is a quadratic residue modulo p. For U_n=(2^n+1)/3, if r|n-2 then U_n=5/3 mod p; if r|n+2 then U_n=5/12 mod p. Both are nonzero and have squareclass 15. Thus (U_n/B_r)=(15/B_r), also at nonprimitive primes.

The standard cyclotomic order/LTE lemma (cf. #198/#201) gives the following exact correction. If P is the largest prime of r and m=r/P^v_P(r), define E_r=P when ord_P(2)=m and E_r=1 otherwise. Then E_r divides B_r, all primes of B_r/E_r have exact order r, and if E_r=P its valuation in B_r is one. Indeed a nonprimitive p requires r=ord_p(2)*p^a; its order divides p-1, so p is the unique largest prime of r. The valuation formula follows by subtracting the LTE valuations for consecutive p-primary layers. In particular for r a prime power E_r=1, since order 1 would require p|2-1.

For eligible r, (15/(B_r/E_r))=-(15/E_r). Whenever (15/E_r)=+1, some odd-valuation prime p|B_r/E_r has (15/p)=-1 and ord_p(2)=r, so p>=2r+1. Distinct r give distinct primes. For squarefree composite r the only possibly spoiled index associated to P is r=P*ord_P(2). The smallest prime of a fixed shift cannot spoil a squarefree index, since a nontrivial order would contain a smaller prime factor of that shift. For the n+2 shift, only P=1 mod 8 can spoil an index: n=-2 mod P and odd order imply both (-2/P)=(2/P)=+1, hence P=1 mod 8.

In particular there is a primitive negative-character candidate for EVERY composite N in {n-2,n+2}. Proof: N=3 mod 4. If it has a prime factor q=1 mod 4, use r=q. Otherwise all prime factors are 3 mod 4. If some is repeated use r=q^2. Both are eligible with no correction. If all are simple, the number w of factors is odd and w>=3. With q1<q2<...<qw choose r=q1*qw and r=q2*qw; both are eligible, at most one spoiled, since their required orders of qw differ. This proves existence without factoring any exponentially large cyclotomic value.

In particular every odd square n with 3 not dividing n has a candidate from n+2: it is divisible by 3 and greater than 3. If both shifts are prime (e.g. n=81), this theorem does not guarantee one.

Quantitative version: for composite or prime N=3 mod 4, let w=omega(N), t=# of prime factors q=3 mod 4, and A=sum_(q|N,q=3 mod 4)(v_q(N)-1). There are 2^w-1-t eligible squarefree orders and A eligible repeated prime-power orders. The count of distinct guaranteed primitive candidates is at least max(0,2^w-1-t + A -(w-1)), with the exact correction test or the n+2 restriction improving this bound. Orders for the two shifts do not overlap since gcd(n-2,n+2)=1. This is a candidate count, not a count of admissible witnesses.

## 3. Actual discriminant witnesses

If any candidate p satisfies 2p^e<=n<3p^e, e>=1, it proves D_n=disc(F_n) nonsquare, including the ramified case p|n. Set Q=p^e. In Z_(p)[X], Q F_n reduces to (X+X^2/2)^Q, and G_n=F_n'=1+...+X^(n-1) is monic. By multiplicativity and the monic resultant identity (including inseparable G_n),

    Res(G_n,Q F_n)=2^(-(n-1)) U_n mod p.

The discriminant identity is D_n=n Q^(-(n-1)) Res(G_n,QF_n) for n=1 mod4. Since n is a square and n-1 is even, the normalized unit has the same p-adic squareclass as U_n, which is nonsquare by the character above. This is the #151 bridge independently restated; formal linkage remains to be checked.

Example of a new repeated odd-order construction: n=169,p=73,r=9,e=1, and n=12769,p=73,r=9,e=2 (the latter in the hard third dyadic quarter). The square roots are 13 and 113, n=-2 mod9, Phi_9(2)=73, ord_73(2)=9, (15/73)=-1. These orders are outside the squarefree-index construction #191 and the repeated even-order constructions #198/#201. Other examples (n,p,r,e): (32761,13367,41,1), (26569,11119,51,1), (100489,37537,391,1). No claim that these degrees were uncovered by all prior sieves.

For any fixed eligible r and certifying p for which s^2=+/-2 mod r is soluble, pick one odd square-root residue class modulo 2r. Since log_2 p is irrational, infinitely many e place (5/2)p^e in the interior of the hard dyadic third quarter with a fixed relative margin. Rounding its square root to that residue class costs O(r), so the relative error tends to zero; the second-band inequalities and hard-quarter placement both persist. Thus infinitely many actual degrees, but not a pointwise theorem for prescribed n.

## 4. Exact obstruction and verification

At n=49, n-2=47 and n+2=51=3*17. All eligible orders dividing the two shifts are exactly 17 and 51. Every primitive prime for either has p>=2r+1>n/2, so no exponent e>=1 is admissible. Nevertheless p=19 is an actual second-band witness (U_49=14 mod19), outside this route. Thus even this all-index exact character criterion for the two shifts is not pointwise sufficient. This is not a counterexample to Yamamura.

Local Python 3.13.5, SymPy 1.14.0 exact replay: 500 Jacobi comparisons for every odd r=3..1001; seven nonprimitive corrections; 60 complete small cyclotomic factorizations and order checks; 8403 composite shift existence certificates over odd s=3..10001; exhaustive scan of primes p<=200000 and all admissible powers for odd roots s<=100000 satisfying eligible exact order and s^2=+/-2 mod r, with 4378 tuples (25 ramified), 4230 distinct roots, 472 hard-quarter roots, 1835 repeated-order roots (25 hard-quarter tuples). One independently computed full degree normalized modular resultant at n=169, p=73, e=1. PASS, 4.35s, RSS 131972 KiB. Scope is restricted to this criterion and these ranges, not all possible local witnesses. The exact order theorem is mathematical, not inferred from finite checks.

Replay: python3 Yamamura/Research/check_odd_order_two_shift.py

Lean/lake/elan absent on PATH; git ls-remote failed DNS (Could not resolve host: github.com). Lean/cache/project unit tests/verifier NOT RUN. First formal goal: prove the two Jacobi signs from the Mobius product, reducing the second to the even total exponent in the support of mu; next connect the primitive correction and band bridge. Commands on a Lean-enabled checkout:

    python3 Yamamura/Research/check_odd_order_two_shift.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining mathematical obstacle is admissibility for an arbitrary prescribed odd square (or a different global argument). This work deliberately does not promote any graph node to formal/linked. No complete proof or refutation claimed.
