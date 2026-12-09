# Composite conductor Teichmüller cuts and simultaneous CRT budgets

Refs #1 (target, exploration; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550165998), #253/#254/#301/#305/#315/#328/#373/#395/#396/#397. Primary role: mathematical research. Base 00c744462ecc6345bdaab4d24841d3acf07b9029. Credit #253 for coset multiplicity, #305 for the prime-square kernel congruence, #315 for prime-power layer filtration, #328 for the single-modulus monomial count, #396 for all-depth local parity, and #397 for exact squareclass compression. The delta is the general composite conductor cut (including other ramified primes) and simultaneous moduli with an explicit correction for the q-primary part of the radical residue degree. This is a global restriction on cancellation, not universal nonsquareness.

## 1. Actual support theorem

Fix an odd square n=s^2>1, L=lcm(1,...,n), A=L F_n and R_d=Res(Phi_d,A) for d>1 dividing n. These are positive odd integers: complex conjugate pairs give positivity, and A mod 2 is a nonzero monomial. The rational discriminant has squareclass product_d R_d. Write h_q=odd part of q-1, j=v_q(d)>0, and

    t_q(d)=max({0} union {v_q(l-1): primes l|d, l!=q}),
    U(n,q,t)=max{u>=0: q^u (q^max(u-t,0)+1)<=n},
    k_q(d)=max(1,j-U(n,q,t_q(d))).

**Theorem.** For every odd prime p!=q with v_p(R_d) odd,

    p^h_q = 1 (mod q^k_q(d)).                              (1)

This applies without any upper bound on p and even when p divides d (provided p!=q). For p<=n the stronger level max(1,j-b), b=max{u:q^u<s}, holds. When q is the largest prime of d, t=0 and U=b. At n=q^2, d=q^2, U=0 and this recovers #305. At n=q^(2a), d=q^j it recovers and packages the high-layer restriction into a cut congruence.

Proof. Let d0=d/p^v_p(d)>1, f=ord_d0(p), B=ord_rad(d0)(p), J=d0/gcd(d0,p^B-1). The residue degree f divides v_p(R_d), even at ramified primes, by the norm of prime ideals; thus f is odd. LTE at each prime of d0 gives f=B J. Put w=v_q(p^ord_q(p)-1) and u=max(0,j-w). We have v_q(f)>=u and v_q(B)<=t_q(d), since B is the lcm of orders at the primes of d0 and each order divides l-1. As ord_q(p)|q-1, LTE gives v_q(p^B-1)=w+v_q(B), so v_q(J)=max(0,u-v_q(B))>=max(0,u-t_q(d)). Thus q^u<=f and q^max(u-t,0)<=J.

For p<=n, write p^e<=n<p^(e+1), m=floor(n/p^e). A modulo p is a unit times H_m(X)^(p^e), with H_m=sum_{i=1}^m X^i/i. Any common root of Phi_d and A has exact order d0, including ramification. Its minimal polynomial has degree f<=m-1, since H_m has a root at 0. As m<p and m p^e<=n, m<s. Hence u<=b, and (J+1)f<=m(m-1)<=n. This directly handles all other ramified primes without assuming tame valuations or shallow wild fibres.

For p>n, use the actual full-coset inequality (J+1)f<=n of #253. For completeness, a root z of F_n of order d projects to y=z^J of order c=d/J and residue degree B. Its entire J-root fibre consists of roots of F_n. Set M=n/J and write F_n(X)=X^J B_J(X^J)+sum_{r=1}^{J-1} X^r B_r(X^J), where B_r(Y)=sum_{h=0}^{M-1}Y^h/(Jh+r) for r<J and B_J(Y)=Y^-1+sum_{h=0}^{M-1}Y^h/(Jh+J). Thus all B_r vanish at y. With D=JY d/dY and S=sum_{h=0}^{M-1}Y^h, (D+r)B_r=S for all r. For C=sum_{r=1}^J (-1)^(r-1) binom(J-1,r-1) B_r, finite differences annihilate the powers (-r)^i for i<J-1. Iterating the equation shows D^k C(y)=0 for k<=J (the last possible term is a multiple of S(y)=0). The polynomial YC is nonzero of degree M (its constant coefficient is (-1)^(J-1)); hence each of the B conjugates of y has multiplicity at least J+1. All denominators and factorials are units since p>n; c>1. Therefore (J+1)B<=M, giving the asserted inequality.

Combining both cases yields q^u(q^max(u-t,0)+1)<=n and so u<=U. Hence w>=j-U, and w>=1. Finally ord_q(p) divides h_q because f is odd. LTE, or simply raising p^ord_q(p) to the integer h_q/ord_q(p), proves (1). No distribution assumption. QED.

## 2. Global cuts, including all primes above n

For a block B of conductor indices let K_B be the positive squarefree kernel of product_{d in B} R_d. Let B^c be its complement in the full divisor set. Equivalently K_B=sf(E_B) for the #397 actual Smith cut energy. For q and level k>=1 put H(q,k)={d:k_q(d)>=k}, with level zero for q not dividing d.

If the actual discriminant is square, K_B=K_{B^c} for every B. In particular, whenever one side is a nonempty subset of H(q,k), every prime p!=q in the common kernel must satisfy (1), and

    (K_B / q^v_q(K_B))^h_q = 1 (mod q^k).                  (2)

This is stronger than testing the quadratic character at q: for k>=2 it constrains the q-primary part of the canonical squarefree integer, not the q-adic squareclass alone. It is a necessary condition, not a homomorphism on arbitrary squareclass representatives; the canonical squarefree kernel is essential. If p!=q violating (1) divides the lower cut kernel, or if (2) fails, the total discriminant is nonsquare. More specifically, p has an odd full valuation in the former case.

For a cut B, let K_B^{>n}=K_B divided by the product of its prime factors <=n. The #396 conductor-wise local formula can remove those small primes exactly; no assumption that the individual factors are locally square is made. Under total squareness K_B^{>n}=K_{B^c}^{>n}. If one side lies in H(q,k), then (K_B^{>n})^h_q=1 mod q^k. Failure proves there is an odd valuation at a prime >n, even if every local test at primes <=n has failed. This is an exact necessary higher-lifting condition on the tail of the #397 energy, not a proof that it fails for every n.

## 3. Simultaneous CRT collision budget

For any distinct d,c and primes q|dc take k_q=max(k_q(d),k_q(c)), level zero when absent. More generally one can use any sound higher level obtained by restricting the prime sector. Define

    M=product_{q|dc} q^k_q,  H=product_{q|dc} h_q.

Every odd common-support prime p not dividing n lies in a subgroup of (Z/MZ)^* of order H, by (1), CRT and cyclicity of (Z/q^kZ)^*. Every prime >n is covered. If t distinct such primes are <=P, then for every integer a>=1,

    binom(t+a,a) <= H (1+floor((P^a-1)/(2M))).             (3)

Indeed all products of the t primes with total exponent at most a are distinct by unique factorization, odd, at most P^a, and in one of H residue classes mod M, hence H residue classes mod 2M. Counting those classes proves (3). If P^a<=2M, then t<=(a! H)^(1/a), so their total logarithmic mass is <=(a!H)^(1/a) log P. This extends the single-prime-depth budget #328 to simultaneous moduli for actual composite conductor pairs.

Under the square hypothesis, every prime >n in K_B divides some R_d and R_c to odd powers with d in B, c in B^c. Assign it to one such pair. For each pair its assigned primes <=P obey (3). Consequently the logarithmic mass of the common cut kernel in (n,P] is bounded by log P times the sum over cross pairs of their individual integer t bounds from (3), minimized over a. This is a global constraint on the available collision mass, and can be combined with the tensor-index capacities of #373/#395 or independent lower bounds on K_B. There is no upper bound here on the mass beyond P, nor any exclusion of K_B=1.

## 4. Actual controls and verification

Hard n=891^2=793881=3^8*11^2 has q=3, t=0 on all its conductors, U=6. The high block H(3,2) is exactly {6561,72171,793881}. Every odd-support prime other than 3 of its product is 1 mod 9. Thus total squareness would force the complementary q-free kernel to have that same support restriction. At p=67 (4 mod 9), e=3, m=2, the only nonidentity singular root is -2 mod 67, of order 33 in the complementary block. Its nth-root lift mod 67^2 is 3147. Direct full n-term normalized evaluation gives 67^3 F_n(3147)=871=13*67 mod 67^2. All other conductors are units; the complementary kernel contains 67, which cannot occur in the high kernel. This is an actual hard-degree cut violation, already accessible by the local band-two criterion, not a new degree frontier. At p=793939>n, p=4 mod 9, the order at d=6561 is 2187, odd and less than n/2, but J=2187 and J(J+1)>n exclude this candidate from actual support. This illustrates the above-degree restriction, not actual divisibility of a low norm.

Independent Python 3/SymPy 1.14.0 exact checker: 1242 integer-norm valuation rows for n=9,25,49,81,225 (9 positive, 6 odd), full 793881-term evaluation in the hard control, 80 CRT monomial inequalities and exact subgroup cardinalities. The result is proved for all n, not inferred from these controls. No full large kernel computed. Lean 4.36.0 now compiles `Yamamura.Research.CompositeTeichmullerCut`: kernel-checked lifting-capacity implications, subgroup product closure, exact hard mixed-square dimensions, and replay dimensions. LTE/Teichmüller order bounds, cyclotomic norm/coset support, CRT subgroup construction, monomial collision counting, and concrete valuation bridge remain unformalized. Local verification: PASS exact Python/SymPy checker (1242 integer-norm valuation rows, full 793881-term hard modular evaluation, 80 CRT monomial cases); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No Target/Result/graph/STATUS/route/workflow/verifier changes.

Remaining gap: force a violation of (1)/(2)/(3) for some cut, or an independent local witness for every remaining hard square. Fully lifted split primes remain possible, as does an all-even valuation matrix. In particular none of these congruence restrictions excludes K_B=1. No complete proof or universal prime existence claimed. First formal goal: compile CompositeTeichmullerCut.lean, then prove the order/LTE arithmetic and actual norm bridges, using #253 and #396. Replay:

    python3 Yamamura/Research/check_composite_teichmuller_cut.py
    lake exe cache get
    lake env lean Yamamura/Research/CompositeTeichmullerCut.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean verification status

`Yamamura.Research.CompositeTeichmullerCut` now compiles under Lean 4.36 and is kernel-checked: lifting capacity `q^u(q^(u−t)+1) ≤ n` from coset hypotheses, its impossibility contrapositive, and multiplicative closure of the kernel residue subgroup. Registered as graph node `composite-teichmuller-cut-input`. LTE/order bridges, actual coset multiplicity, and CRT budget assembly remain unformalized.
