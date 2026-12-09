# Repeated prime-power shifts and a divisor-weighted lower bound on the band-two conductor

Refs #1 (target/exploration), #89, #141, #161, #151, #182, #189, #191. Primary role: mathematical research. Candidate, not an unconditional resolution of the target.

## 1. New nonsingular band-two witness pool at repeated indices

Let n=s^2>1 with s odd, let q be a prime congruent to 11 mod 12, and suppose q^a divides n-3 for an integer a>=2. Put d=q^a. There is a prime p>=2d+1 with ord_p(2)=2d, (3/p)=-1, and odd valuation in Phi_(2d)(2). If p does not divide n and there is an integer e>=1 with 2p^e<=n<3p^e, the band-two criterion of #151 certifies nonsquareness of disc(F_n).

Proof: write X=2^(q^(a-1)); since q^(a-1) is odd and >=3, X=8 mod 12. The cyclotomic value is
 V=Phi_(2q^a)(2)=(X^q+1)/(X+1)=1-X+X^2-...+X^(q-1).
Modulo 12 each paired contribution X^(2j)-X^(2j-1), j>=1, is 4-8=-4. Thus V=3-2q=5 mod 12. In particular gcd(V,6)=1 and Jacobi(3,V)=-1 (quadratic reciprocity). Some odd-valuation prime divisor p of V therefore satisfies (3/p)=-1.

For completeness, the standard LTE cyclotomic valuation formula for odd prime l and f=ord_l(2) says that v_l(Phi_M(2)) vanishes unless M=f or M=f*l^b (b>=1), in the latter case equaling 1. This follows by applying Mobius inversion to v_l(2^h-1): the constant v_l(2^f-1) survives only for M=f, and the sum of v_l(h/f) survives only for M/f a positive power of l. A nonprimitive prime of V would be q, and would require ord_q(2)=2, implying q|3, impossible. Hence p has exact order 2d, and p=1 mod 2d. Odd n and d imply n=3 mod 2d, so 2^n=8 mod p. As n=s^2 is nonzero mod p,
 3n(2^n+1)=27s^2=3(3s)^2 mod p.
This is a nonsquare because (3/p)=-1, proving the conditional transfer via the exact hypotheses of #151.

This produces a distinct prime for every pair (q,a) with q=11 mod 12 and 2<=a<=v_q(n-3). The exact orders have repeated prime factors, so are disjoint from the squarefree-order pools in #186/#188/#189/#191. No size or band guarantee for prescribed n is asserted. The result at a=1 cannot be obtained by this calculation: for q=11, Phi_22(2)=683=11 mod 12, with Jacobi(3,683)=+1. The complementary shift n=-3 is impossible here because (-3/q)=-1.

### Explicit hard-quarter example

q=47, a=2, d=2209, p=618521, s=687938095, n=473258822552229025, e=3. Exact checks:
- p is prime, ord_p(2)=4418, p=5 mod 12;
- n=3 mod 4418, p does not divide s;
- p^3=236626482605034761, 2p^3<=n<3p^3;
- Q=2^58=288230376151711744, 6Q<=4n<7Q;
- pow(2,n,p)=8 and pow(3*n*(pow(2,n,p)+1) mod p,(p-1)/2,p)=p-1.
Thus the example lies in the dyadically difficult third quarter and satisfies the nonsingular #151 predicate. This is an exact compressed character check, not a direct full-degree resultant or a new verified Lean theorem. No claim of being uncovered by every other PR.

For fixed q,a as above, 3 is a quadratic residue modulo q (q=11 mod 12), and the two roots lift modulo q^a by Hensel's lemma. Choose a fixed odd residue class of s modulo 2d and a nonzero residue modulo p, possible by CRT. For each sufficiently large e, some s in that class lies in [sqrt(2p^e),sqrt(3p^e)), whose length tends to infinity. Furthermore there are infinitely many such n in the hard quarter: since log_2 p is irrational, e log_2 p+log_2(5/2) visits any closed subinterval inside (log_2(3/2),log_2(7/4)) modulo 1 infinitely often. Choose s in the class within bounded distance of sqrt((5/2)p^e); the relative error tends to zero, preserving both bands on this subsequence. This proves infinite families, not pointwise coverage.

## 2. Divisor-weighted conductor lower bound

For odd s>1, n=s^2, define U_n=(2^n+1)/3 and D=sf(U_n), its positive squarefree kernel. Write r(d)=rad(d). Define eligible divisors d>1 of n by
  d=r(d) OR d>=r(d)^2.
For each eligible d, let V_d=Phi_(2d)(2). Its residue modulo 8 is b_d=3 in the squarefree case, b_d=1 otherwise. Indeed Mobius inversion gives V_d=prod_{h|d}(1+2^h)^mu(d/h), and every h>1 is >=3. Only h=1 contributes modulo 8. For squarefree d, V_d is nonsquare because it is 3 mod 8. For d>=r(d)^2, the exact square-root gap candidate of #141 applies with X=2^(d/r(d)) and squarefree index r(d): d/r(d)>=r(d). This part uses the mathematical proof candidate of #141, not a verified Lean theorem.

Let q be the largest prime divisor of d, u=d/q^v_q(d). Exclude the eligible index d if BOTH ord_q(2)=2u and q=b_d mod 8. Call the remaining set A(s). The cyclotomic valuation formula in section 1 implies any nonprimitive prime divisor of V_d must divide d, have valuation one, and satisfy ord_q(2)=2u; since u divides (q-1)/2 it must be the unique largest prime factor of d. If it exists but q is not b_d mod 8, V_d/q is not 1 mod 8, hence is nonsquare. If it does not exist, V_d itself is nonsquare. Therefore for every d in A(s) there is a prime l_d of odd valuation in V_d with exact order 2d. Distinct indices give distinct primes and l_d>=2d+1.

These primes survive to odd valuation in U_n: l_d>3, and l_d does not divide d. LTE gives v_l(2^n+1)=v_l(2^d+1)+v_l(n/d), where the first term equals v_l(V_d) by exact order. The second is even because n=s^2 and l does not divide d. Consequently
  D >= prod_{d in A(s)} (2d+1).
The real quadratic field Q(sqrt(D)) has conductor at least D when D>1. Also for squarefree s>1, each support t|s, t>1 contributes at least one of d=t or d=t^2: the sole potential nonprimitive prime is the same largest q and cannot have both required residues 3 and 1 modulo 8. This yields a weaker but exception-free bound D>=prod_{t|s,t>1}(2t+1). Stronger bounds use the actual A(s).

For s=q^h with q>=5 prime, every d=q^j, 1<=j<=2h, is eligible and primitive because the exceptional order 2 is impossible. For q=3, d=3 is excluded and all d=3^j, j>=2, remain: V_d/3=3 mod 8. Thus
  D >= prod_{j=1}^{2h}(2q^j+1) (q>=5),
  D >= prod_{j=2}^{2h}(2*3^j+1) (q=3).
The existence of primitive odd valuations at these prime-power indices is already known in #89; the application to the kernel of the single prescribed square degree is the weighted lower-bound use here.

An entirely explicit candidate count follows by including all squarefree d and all powerful d (each nonzero prime exponent >=2). If s=prod q_i^h_i, let w=omega(s), P=prod 2h_i. The two disjoint sets have 2^w-1 and P-1 members. For each q_i, all potentially excluded indices have fixed q-free part ord_q(2)/2 (or none if the order is odd), and at most 2h_i choices of exponent. Hence at most sum 2h_i indices are excluded in this subset; exact residue filters give A(s). The weighted log bound for these two sets before exclusions, using log(2d+1)>log d, is
  2^(w-1) log rad(s) + P sum_i (h_i+1/2-1/(2h_i)) log q_i.
Subtract the sum of log d for the actually excluded indices. The A(s) bound is at least as strong and includes additional balanced mixed-exponent indices.

The criterion of #182 is a sufficient upper-bound condition on log conductor. These lower bounds can certify that its numerical sufficient criterion is inapplicable at a given n; they do NOT show absence of a band-two witness. Nor do they prove log D grows linearly in n. For fixed prime q and h tending to infinity the displayed lower-bound logarithm is O(h^2 log q), far below sqrt(n)/log n. Pointwise existence of an admissible negative character remains open.

## 3. Verification and next steps

Local exact arithmetic replay with Python 3.13.5 / SymPy 1.14.0:
`python3 Yamamura/Research/check_square_degree_conductor_divisors.py`
424 primitive-part checks for eligible odd indices through 1001 after exclusion, 485 pairwise coprimality checks on selected divisors of s^2 for odd s<=151, 5 completely factored kernels at s=3,5,7,9,11, 12 prime-power congruence checks (q<=83, a=2,3), plus the hard-quarter witness. PASS, 1.96 s / 128776 KiB in the working container. Fresh checkout replay not run. No claim of exhaustive pointwise verification.

Lean/lake/elan unavailable (lean and lake absent on PATH). Lean/cache/repository tests/verifier NOT RUN. First formal goal: prove the alternating geometric sum identity Phi_(2q^a)(2)=sum (-X)^j and mod-12 residue 5 at repeated q=11 mod 12; then the primitive order lemma, quadratic reciprocity, and link to #151's band-two criterion. For the conductor bound, formalize the cyclotomic LTE valuation formula and import/prove #141's gap lemma; no graph promotion.
Next commands:
```
python3 Yamamura/Research/check_square_degree_conductor_divisors.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
Target, graph, route unchanged. Full Yamamura conjecture remains open.
