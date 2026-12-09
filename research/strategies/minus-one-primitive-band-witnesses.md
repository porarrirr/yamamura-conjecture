# Primitive minus-one witnesses and exact exceptional indices

Refs #1 (target/exploration), #151 (second-band bridge), #177 (complementary plus-one construction), #170 (Fermat factors), #168 (dyadic hard quarter). Primary role: mathematical research. No change to Target, Result, graph, or route. Mathematical candidate, not Lean-verified.

## 1. Local bridge (including p dividing n)

Let n>1, n=1 mod 4, p>=5 prime, q=p^e with e>=1 and 2q<=n<3q. Write F_n=1+sum_{k=1}^n X^k/k, G_n=(X^n-1)/(X-1), A=qF_n. The coefficients of A are p-integral and its reduction is (X(X+2)/2)^q: only k=q,2q survive. Since G_n is monic of degree n-1, constant coefficient 1, multiplicativity and evaluation of resultants (no separability assumption) give

    Res(G_n,A) = 2^(-(n-1)) (2^n+1)/3 mod p.

Indeed Res(G_n,X)=1, Res(G_n,X+2)=G_n(-2)=(2^n+1)/3 and raising to q is the identity in F_p. The discriminant identity is q^(n-1) disc(F_n)=n Res(G_n,A), with positive sign because n=1 mod 4. If ord_p(2)|n then 2^n=1 mod p, so the resultant is a p-unit of squareclass [2/3]=[6] in Q_p^*/Q_p^{*2}; q^(n-1) is a square. Thus the discriminant has exact local class [6n], even if p|n. When n=s^2, s odd, and ord_p(2) is odd dividing n, 2 is a square mod p; the discriminant is a nonsquare iff (3/p)=-1. Such p are necessarily 7 or 17 mod 24. In particular every p of that kind with squarefree exact order d|s supplies a witness as soon as the second-band inequality holds. No claim that all such primes are admissible.

## 2. Exact primitive-part character for squarefree odd d

For odd squarefree d>1 let C_d=Phi_d(2)>0. By the cyclotomic product formula C_d=prod_{a|d}(2^a-1)^mu(d/a). All a are odd, hence each factor is 1 mod 3; for a>1 it is -1 mod 4, and the a=1 factor is 1. The sum of the exponents with a>1 is -mu(d), odd. All factors are units mod 12, so C_d=7 mod 12 and the Jacobi symbol (3/C_d)=-1.

If p|C_d and p does not divide d, X^d-1 is separable mod p and its cyclotomic factors are coprime there, so ord_p(2)=d. If p|d, write d=pm. Since d is squarefree, p does not divide m, and Phi_{pm}(X)=Phi_m(X^p)/Phi_m(X). Mod p the polynomial identity becomes Phi_{pm}(X)=Phi_m(X)^(p-1) (cancel the nonzero polynomial), so p|C_d iff ord_p(2)=m. Since m divides p-1, p is the largest prime factor P of d. Moreover in this case v_p(C_d)=1: p divides 2^m-1 only through Phi_m(2) (exact order), and divides 2^(pm)-1 only through Phi_m(2) and Phi_{pm}(2). For any divisor b of pm, if p divides Phi_b(2), either b=m or b=pm by the same separability/identity argument. LTE gives v_p(2^(pm)-1)-v_p(2^m-1)=1.

Define E_d=P if ord_P(2)=d/P and E_d=1 otherwise; define C_d^prim=C_d/E_d. Then every prime factor of C_d^prim has exact order d, and

    (3/C_d^prim) = -1                 if E_d=1,
                  -(3/P)             if E_d=P.

Thus except for an index d=P ord_P(2) with (3/P)=-1, there is at least one primitive prime p with (3/p)=-1 and odd valuation in C_d. The exception is genuine, not just a deficiency of the proof: Phi_21(2)=2359=7*337, ord_7(2)=3, ord_337(2)=21, and (3/337)=+1. There is no primitive negative-character prime for d=21.

For R>1 odd squarefree with k=omega(R), among its 2^k-1 nontrivial divisors at most k-1 can be exceptional: for each possible largest prime P there is at most the single index P ord_P(2); the smallest prime of R cannot be the largest prime of an exceptional divisor (ord_P(2)>1). Distinct d give disjoint sets of exact-order primes. Consequently there exist at least 2^k-k distinct negative-character primitive candidates among all nontrivial divisors of R. This bound is sharp for R=21: the only candidates are 7 and 127 from d=3 and d=7 respectively. For every odd s>1 take R=rad(s). In combination with #177, the two constructions yield at least

    2^omega(s) - omega(s) + 2^omega((s^2+1)/2) - 1

distinct potential primes before band restrictions; their orders are respectively odd and even, hence they cannot coincide. The count does NOT imply a single admissible prime.

## 3. Infinite families, logarithmic density and simultaneous hard-quarter witnesses

Fix a selected p of odd squarefree order d and (3/p)=-1. On odd positive s divisible by d, the second-band criterion is periodic in log(s) with period log(p)/2, and occupies fraction log(3/2)/log(p). The hard dyadic quarter (Q=largest power of 2 <= s^2; 3Q/2<=s^2<7Q/4) is periodic in log(s) with period log(2)/2 and occupies fraction log(7/6)/log(2). Their period ratio is irrational (distinct primes). Continuous torus equidistribution, e.g. integrate each nonconstant character and use trigonometric approximation to these intervals, gives joint logarithmic density equal to the product. Passing from the integral to sums over odd s divisible by d costs O(1): the sum of reciprocal endpoints of these exponentially spaced intervals is finite, and on each interval the progression harmonic sum differs from (1/(2d)) times the logarithmic length by O(1/left endpoint). Endpoints and initial finitely many e are harmless. Therefore the subset of all positive integers s with these properties has logarithmic density

    (1/(2d)) * (log(3/2)/log(p)) * (log(7/6)/log(2)).

The ramified subfamily p|s has the same formula with 2pd in the denominator (p does not divide d). These are positive logarithmic densities, not natural density claims.

For any finite set of selected primes with orders dividing a fixed odd squarefree R, homogeneous simultaneous Dirichlet approximation gives arbitrarily large t with t log(p_1)/log(p_i) arbitrarily close to integers e_i. Then an odd multiple s of R nearest sqrt((5/2)p_1^t) has vanishing relative rounding error, and all selected primes meet the band simultaneously for sufficiently small approximation error. This yields arbitrarily many simultaneous witnesses for suitably chosen R, using the candidate count above; it does not automatically give a hard-quarter family.

There is an explicit simultaneous HARD-quarter seed: s0=42735, n0=1826280225, Q0=1073741824. Four witnesses (p,d,e) are (31,5,6), (881,55,3), (27751,555,2), (29191,105,2). The respective p^e are 887503681, 683797841, 770118001, 852114481. All inequalities are strict and all d divide s0. For a common recurrence, choose arbitrarily large integer t with t log(2)/log(p_i) within epsilon_i of integers k_i (simultaneous Dirichlet approximation, with exact recurrence multiples allowed). Put s_t equal to the nearest odd multiple of lcm(d_i)=42735 to sqrt(n0*2^t). The rounding error is o(1) relative; p_i^(e_i+k_i) differs multiplicatively from p_i^e_i*2^t by arbitrarily small error. The original strict band and dyadic inequalities persist, so this constructs infinitely many hard-quarter square degrees with these four witnesses, without any unproved rational-independence assertion for three or more reciprocal logarithms.

## 4. Exact finite checks and limitation

Local Python 3.13.5 / SymPy 1.14.0 replay:
    python3 Yamamura/Research/check_minus_one_primitive_band.py 200000 100000

PASS (2.36 s, peak RSS 136492 KiB). 41 squarefree cyclotomic evaluations d<=101, 18 complete factorizations d<=45, three full-degree modular resultants (one positive, two negative controls), seven exact coefficient reductions and compressed degree-two multiplication determinants (three ramified). In the bounded scan, 1892 eligible primes p<=200000, all odd s<=100000 divisible by their squarefree exact order and all admissible e>=1: 8255 witness triples, 7594 distinct roots, 589 ramified triples, 1042 hard-quarter roots. The same-bounds #177 plus-one scan finds 7338 roots, of which 155 coincide with those 1042 hard-quarter minus roots; 887 hard-quarter roots are not hit by that restricted plus-one scan. This comparison is not new coverage over every previous PR (e.g. #166 already reports much larger finite coverage). Source equivalent to local replay, fresh checkout not run.

Pointwise failure of the restricted route: n=49=7^2 lies in the hard dyadic quarter, but the only nontrivial squarefree divisor of 7 is 7, with Phi_7(2)=127 prime, and 2*127>49. Thus the minus-one squarefree-order criterion alone cannot prove every degree. This is not a Yamamura counterexample: #151 gives p=19 for n=49. Unrestricted exact-order witnesses (including nonsquarefree orders) or other bands may still apply. The central remaining mathematical goal is an admissible witness for every degree, rather than a count of potential primes.

## 5. Verification / handoff

Lean/lake/elan unavailable, git ls-remote failed DNS. Lean, cache, project tests, scripts/verify.py NOT RUN; no promotion in proof graph. First formal goal: cyclotomic product evaluation mod 12 and primitive-part factorization for squarefree d (separability and LTE), then resultant squareclass [6n] without p∤n using the #151 determinant/resultant framework. Next commands:
    python3 Yamamura/Research/check_minus_one_primitive_band.py 200000 100000
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No complete proof or refutation claimed.
