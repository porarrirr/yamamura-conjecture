# Fixed-offset exceptional primes and fourth-band Frobenius norms

Refs #1 (graph node target, exploration), #2, #68, #75, #93. Primary role: mathematical research; the cubic multiplication determinant identity is Lean verified, while finite-field norm instantiation is not. Candidate proof, not Lean-verified; no change to Target, graph, or active route. Unlike #75 (exterior norms under gcd(n,p(p-1))=1), the fixed-offset result below allows arbitrary gcd(n,p-1); unlike #93 it works in every fixed leading band.

## 1. Nonzero integer certificates for all singular fixed-offset primes

Let m>=2, p>m an odd prime, e>=1, q=p^e, n=mq+k with 0<=k<q and p not dividing n. Define H_m(X)=sum_{i=1}^m X^i/i and G_n=1+X+...+X^(n-1). Put d=m-1, L=lcm(1,...,m)/m, P_m=m H_m/X, and Q_m(T)=L^d P_m(T/L). Q_m is monic integral: the denominators of coefficients of P_m divide L, and every nonleading term is multiplied by at least one L. Write beta_i=L alpha_i for the roots of Q_m, counted with multiplicity.

Define integers
  U_(m,k)=product_i (beta_i^(k+m)-L^(k+m)),
  V_(m,k)=product_(i != j) (beta_i^k beta_j^m-L^(k+m)).
They are symmetric polynomials with integer coefficients in the beta_i, hence integers. The empty off-diagonal product is 1. Both are nonzero. Indeed all complex roots alpha_i of P_m satisfy 1<|alpha_i|<=2. For the lower bound, H_m/X has strictly decreasing positive coefficients a_j. If z is a root with |z|<=1, multiply by 1-z to get
  a_0=sum_(j=1)^d (a_(j-1)-a_j) z^j + a_d z^(d+1).
The triangle inequality excludes |z|<1; equality on the unit circle forces z=1 by the j=1 term, and 1 is not a root. For the upper bound, the coefficients of (H_m/X)(2X) are nondecreasing, since the successive ratio is 2j/(j+1)>=1. Apply the same strict interior exclusion to the reciprocal polynomial, with merely nonincreasing coefficients; it has no root of modulus <1. Thus |alpha_i|<=2. Consequently alpha_i^k alpha_j^m cannot equal 1.

Modulo p, qF_n=H_m^q. If the normalized resultant R=Res(G_n,qF_n) is zero, some alpha is a common root of H_m and G_n in an algebraic closure of F_p. It is neither 0 nor 1 since G_n(0)=1 and G_n(1)=n !=0. It satisfies alpha^n=1. Frobenius permutes the roots (as a multiset) of P_m, so for some indices i,j, alpha=alpha_i and alpha^q=alpha_j in the reduction of the splitting multiset. Hence alpha_i^k alpha_j^m=1, and after scaling, beta_i^k beta_j^m=L^(k+m). Since p does not divide L, p divides U or V by symmetric polynomial specialization. No assumption of separability of Q_m is required here.

This gives a finite exact exceptional set for every pair (m,k), simultaneously for all e. It also yields an explicit offset obstruction, with r=d max(1,d-1):
  0<|U|<=2^d (2L)^(d(k+m)),
  0<|V|<=2^(d(d-1)) (2L)^((k+m)d(d-1)).
Thus singularity requires
  k >= log(p)/(r log(2L)) - m - log(2)/log(2L).
This is a nonsingularity result, NOT a nonresidue result. Prime gaps may prevent finding p with an offset below this bound, as in the near-half obstruction #87. Exact computation: U is Res(Q_m,T^(k+m)-L^(k+m)); U*V is the iterated resultant of Q_m(X), Q_m(Y), X^k Y^m-L^(k+m), with the monic Q_m as first argument in each resultant. Reduce before taking resultants for efficiency. Only absolute integer values/divisibility are needed in the replay.

## 2. Exact fourth-band character, all Frobenius types

Let p>5, e>=1, n odd with 4p^e<=n<5p^e; set k=n-4p^e. In this band P_4=(3X^3+4X^2+6X+12)/3 and Q_4=T^3+4T^2+18T+108, L=3. Let sigma denote Frobenius on its three roots modulo p, counting multiplicity. Set
  C_sigma(k)=product_(i=1)^3 (beta_i^k beta_(sigma^e(i))^4 - 3^(k+4)).
Then the Legendre symbol of Res(G_n,p^e F_n) is exactly (-C_sigma(k)/p). In particular for odd square n this is the discriminant's normalized character, and -1 certifies nonsquareness.

Proof: p^e F_n mod p=H_4^(p^e); its resultant equals Res(G_n,H_4) in F_p. Since n-1 is even, the resultant symmetry and leading coefficient 1/4 contribute only square factors. The root zero contributes G_n(0)=1, and product_i(alpha_i-1)=-P_4(1)=-25/3 is a unit. Thus the remaining norm is
  product_i G_n(alpha_i)= -C_sigma(k)/(25*3^(3(k+4)-1)).
Here alpha_i^n=beta_i^k beta_(sigma^e(i))^4 / 3^(k+4) in characteristic p, and 3(k+4)-1 is even because k is odd. This proves the sign including zero. For odd square n, n and p^(e(n-1)) are squares and the discriminant sign is positive. C_sigma(k) is computed without constructing splitting fields: it is the determinant of multiplication by T^k(T^(p^e))^4-3^(k+4) in F_p[T]/Q_4. Direct alpha-basis exponentiation supplies an independent control. For e=1 and n=s^2 odd, k=5 mod 8 and 0<k<p.

A separate necessary condition for singularity in any fixed band is gcd(n, product_(f=1)^d (k^f-(-m)^f))>1, provided p does not divide n. A common nonidentity root has degree f<=d, order t>1 dividing both n and p^f-1. Since p^e=multiplicatively invertible mod t and m p^e=-k mod t, raising to f yields k^f=(-m)^f mod t. This is often cheaper than integer norms. It is only necessary, not sufficient.

## 3. Fourth-band nonlinear singularities excluded for all odd prime powers with index prime >=5

Let n=ell^a, ell>=5 prime, a>=1, p>7 prime, 4p^e<=n<5p^e. If R vanishes, every common root of G_n,H_4 lies in F_p; necessarily ell|p-1 and ell|k+4. In particular k<ell-4 excludes all singularities. This extends the relevant prime-square conclusion of #75 to all exponents and gives an elementary argument independent of the exterior norm factorization.

Proof: p!=ell (otherwise the leading band is 1). Let alpha be a common root, degree f<=3. Its order is ell^b with b>=1. If ell|p-1 then v_ell(p^f-1)=v_ell(p-1) because ell>f (factor the geometric sum, which is f mod ell). Thus ell^b divides p-1, making alpha linear. If ell does not divide p-1, the norm alpha^(1+p+...+p^(f-1)) in F_p has order dividing ell^b and p-1, so it is 1. A linear root cannot then occur. For f=3 the norm of the three roots of monic P_4 is -4; equality to 1 forces p=5. For f=2, the conjugate pair has product 1 and the remaining root must be -4; evaluating 3X^3+4X^2+6X+12 at -4 gives -140, forcing p in {2,5,7}. Both contradict p>7. Hence all common roots are linear, and ell divides p-1. Since n=4p^e+k, reduction mod ell gives ell|k+4. No claim for ell=3 or p=7.

## 4. Replay and limitations

Executed Python 3.13.5 / SymPy 1.14.0:
  python3 Yamamura/Research/check_near_fourth_permutation_norm.py --max-root 100001 --full
49,998 odd roots 7..100001, descending fourth-band primes, 100,364 prime trials: 49,997 negative witnesses, 50,367 positive signs, zero singular trials. Sole miss s=7 (n=49) is a failure of this band only; #92 gives a separate certificate. Maximum successful offset 1493 at s=82641,p=1707383347; max prime trials 16 at s=42403. 198 independent alpha-basis comparisons, 322 exhaustive small-square comparisons, 114 p-power-band controls, 8 full polynomial resultants. 122 prime-power fourth-band checks, including the genuine singular case (ell,a,p,e,k)=(17,4,137,2,8445). 24 exact integer norm pairs, 35 independent singular-prime divisibility checks. All passed. Wall 9.52 s, peak RSS 131080 KiB. Finite checks are not proofs of unbounded statements.

Lean/lake/elan unavailable. Lean, cache, repo unit tests and verifier NOT RUN. First formal obligations: the strict complex root bound, symmetric integer norm specialization, and the cubic finite-field norm argument (degree two/three). The latter can be formalized independently of the general complex-root bound. Next:
  lake exe cache get
  python3 Yamamura/Research/check_near_fourth_permutation_norm.py --max-root 100001 --full
  python3 -m unittest discover -s tests
  python3 scripts/verify.py

Remaining mathematical goal: for each individual odd square degree, prove a nonresidue at some prime (or global nonsquareness). The new fourth-band route is complementary to #68/#93, but even nonsingularity for all near-band primes would not force a negative character. No proof of Yamamura or new formal/linked graph status is asserted.
