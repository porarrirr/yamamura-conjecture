# Exact full-cyclic spectral cuts and aggregated actual conductor blocks

Refs #1 (target/exploration, scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544907427), #231/#234/#235/#238/#239/#247/#253–#256/#283/#284/#289–#293/#300/#302/#306/#309/#310/#311. Mathematical research; candidate, not a complete proof. Credit #306 for the cyclotomic Möbius character identity and cyclic 2-subgroup cutoff, #231/#292 for ramified unit projection, and #300/#302 for prior character cuts. No novel total Band-2 witness criterion is claimed.

## 1. Setup, including ramification

Let n=s^2>1 be odd, L=lcm(1,...,n), A=L F_n, R_d=Res(Phi_d,A)>0 for d|n, d>1. By the earlier discriminant bridge [disc(F_n)]=[prod R_d]. Let p>=5 be a prime, e>=1, 2p^e<=n<3p^e, p=3 mod 4, and z=-2 mod p of odd prime order r. Write n=p^a N with p not dividing N (a may be zero). Assume r does not divide N. For p not dividing d, reduction of p^e F_n and Frobenius permutation of primitive d-roots give R_d congruent to (L/p^e)^phi(d) 2^(-phi(d)) Phi_d(z) modulo p. Thus R_d is a p-unit and its character equals that of Phi_d(z). For p dividing d, the p-free unit character of R_d is trivial by #231/#292 (even-degree totally ramified cyclotomic unit norms and uniformizer norm p). The character of the product is therefore the sum of the tame column bits, even in the ramified case. The assumptions exclude zeros in every tame factor. No assertion is made about individual valuations at other primes.

Let G=(Z/rZ)^*, g a generator, B=r-1=2^h m with m odd, M=2^(h-1), and f(j)=lambda_p((z^(g^j)-1)/(z-1)), a function Z/BZ -> F2. Here lambda is the additive Legendre character on units, f(0)=0. Let T act by (Tf)(j)=f(j-1). The antipodal identity f(j+B/2)=f(j)+1 holds because z has odd order and -1 is a nonsquare. For tame d=prod ell_i^b_i, ell_i=g^k_i mod r, J=sum b_i k_i, the actual column bit is

    c_d = (prod_i (1+T^k_i) f)(J).

This follows from the cyclotomic Mobius product as in #306. A unit character row is a dual valuation row: c_d=sum_{t!=p} lambda_p(t) v_t(R_d) mod 2 (R_d positive). A negative total is enough to rule out the all-one kernel relation, without isolation.

## 2. Exact full-cyclic spectral theorem (arbitrary prime residues)

Represent the function as F(X)=sum_{j=0}^{B-1} f(j) X^j over F2 and T as multiplication by X in F2[X]/(X^B+1). Define

    A_f=(X^B+1)/gcd(F,X^B+1).

Then H(T)f=0 iff A_f divides H, by cancellation in F2[X]. For each odd divisor t of m define alpha_t to be the maximum multiplicity in A_f of an irreducible factor of X^m+1 whose roots have multiplicative order t (zero if no such factor occurs). Because X^m+1 is separable in characteristic 2, each irreducible factor has a well-defined root order. The antipodal identity gives (1+T^(B/2))f=1 and (1+T)(1+T^(B/2))f=0. Hence

    alpha_1=M+1, 0<=alpha_t<=M for t>1.

Indeed A_f divides (1+X)(1+X^m)^M; it does not divide (1+X^m)^M, so the extra factor at X=1 is necessary.

For a finite multiset K of nonzero integers 1<=k<B put H_K=prod_{k in K}(1+X^k) and W_t=sum_{k in K, t|k} 2^v2(k). If any k=0, the operator is identically zero. Otherwise:

* H_K(T)f=0 iff W_t>=alpha_t for every t|m.
* H_K(T)f is the constant function 1 iff W_1=M and W_t>=alpha_t for every t>1 dividing m.

Proof: Write k=2^u v with v odd. Then 1+X^k=(1+X^v)^(2^u) and a root of odd order t occurs precisely when t|k, with multiplicity 2^u. This proves the zero criterion. If the output is constant, (1+T) kills it, so A_f divides (1+X)H_K. The multiplicities away from X=1 must be at least alpha_t and W_1>=M. Nonzero output requires W_1<M+1 by the zero criterion, so W_1=M. Conversely these conditions give a nonzero function fixed by the shift T, necessarily the constant 1 in F2. This is an exact classification of constant outputs; a nonconstant output can vanish at a prescribed evaluation J.

For m=1 this recovers #306. For m>1, individual residues outside the 2-Sylow subgroup cannot simply be discarded or projected onto it. Example r=13,p=2731,g=2: f=(0,1,1,0,1,1,1,0,0,1,0,0), A_f=(X+1)^3(X^2+X+1)^2. A single k=4 (odd order 3 modulo the shift) has W_1=4, but W_3=0; the operator is nonconstant, not zero. Exact spectral thresholds preserve the missing odd component.

## 3. Rectangles and arbitrary grouped conductor blocks

For a fixed support I, sum c_d over all d=prod ell_i^b_i with L_i<=b_i<=U_i and 1<=L_i<=U_i. Put K_i=(U_i-L_i+1)k_i mod B and J=sum U_i k_i mod B. Telescoping each difference independently yields

    sum c_d = (prod_{i in I}(1+T^K_i) f)(J).

For the proof, in the cyclic operator ring sum_{b=L_i}^{U_i} T^(-b k_i)(1+T^k_i)=T^(-U_i k_i)(1+T^((U_i-L_i+1)k_i)); multiply and evaluate at zero. Thus Section 2 applies to whole exponent boxes, not only individual norms. In particular a side with K_i=0 makes the whole box character neutral, even if its columns individually have negative characters.

More generally partition the distinct prime factors of N into arbitrary nonempty disjoint groups I_1,...,I_v. Set N_j=prod_{ell in I_j} ell^v_ell(N), K_j=log_g(N_j mod r). For each nonempty S subset of {1,...,v}, let C_S be the sum of the actual column bits over d|N whose support meets exactly the groups S. Then

    C_S=(prod_{j in S}(1+T^K_j) f)(sum_{j in S} K_j).

To prove this, the sum over d|prod_{j in U} N_j, d>1 equals f(sum_{j in U} K_j) by the divisor-product cyclotomic identity, including the empty case f(0)=0. Boolean inclusion-exclusion over F2 gives the formula. This partitions every tame factor exactly once; all ramified columns contribute zero to this unit-character row.

Consequently arbitrary groups of primes whose *product of full prime powers* lies in the 2-Sylow subgroup can be treated by the #306 cutoff even if no individual prime lies in that subgroup. If K_j=0, all grouped cells involving j vanish. If K_j=B/2, the sole-group cell is 1 and all mixed cells involving j vanish, by the antipodal identity. In particular one such group and otherwise neutral groups prove the all-one kernel vector is not killed by the full valuation matrix. This is a factorwise aggregation of the existing total-character test, not an additional universal selection theorem. The spectral theorem gives stronger exact cancellation information for arbitrary mixed residues and exponent changes.

## 4. Exact controls and limitation on reverse induction

At p=2731, r=13, g=2, e=3, both n=(3*75679)^2=51545799369 and n=(3*75703)^2=51578497881 are strict hard-quarter degrees (k=35), in Band 2. Both second factors are prime and neither 3 nor the second factor belongs to the 2-Sylow subgroup modulo 13. Ordered actual tame column bits (i,j)=(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2) for d=3^i ell^j are respectively

    11111110
    10111101

The first has odd total, the second even total. In the second case the pure ell-primary block is negative, but the complement is negative too. Thus persistence of a lower block at this fixed n and p does not imply persistence of the full discriminant witness; the cancellation is in an actual character row, not an abstract auxiliary-prime model. The examples rely on the established modular actual-norm bridge, not computation of the huge integral resultants. This is not a counterexample to the conjecture or a claim about other witness primes.

The exact full sum remains f(log_g N), independent of the partition, by telescoping. Hence a regrouping cannot turn an even total character into an odd one at the same p. The remaining mathematical obligation is to show for every prescribed hard-quarter composite square an eligible p (or another actual local witness, possibly singular or outside Band 2) with nonzero total; the new spectral theorem classifies cancellation but does not establish this existence. No general induction on the number of primes follows solely from these identities. No proof graph promotion.

## 5. Verification and handoff

Hosted V8 exact checker in Yamamura/Research/check_composite_cyclic_spectral_blocks.js checks annihilator polynomials, all constant-output cases for short difference products in four cyclic groups, rectangular telescoping and two actual-character controls. It does not compute full integer resultants. Lean 4.36/lake unavailable, cache, project tests, verifier and fresh checkout NOT RUN. Companion Lean candidate proves elementary additive telescoping only; the spectral theorem and actual-norm bridge are not kernel checked. Next commands: node Yamamura/Research/check_composite_cyclic_spectral_blocks.js; lake exe cache get; lake build Yamamura.Research.CompositeCyclicSpectralBlocks; python3 -m unittest discover -s tests; python3 scripts/verify.py. First unresolved formal goal: annihilator divisibility in F2[X]/(X^B+1), then root-order multiplicities and the actual band bridge. First unresolved mathematical goal: uniform witness selection as above. Target/Result/graph/STATUS/verifier unchanged.

## Lean annihilator transport input

`Yamamura.Research.CompositeCyclicSpectralBlocks` compiled and kernel-replayed clean (interval and rectangular telescoping). Additionally `Yamamura.Research.AnnihilatorTransportInput` kernel-checks the annihilator inputs: divisibility transport of annihilation (`P` annihilates `f` and `P ∣ Q` implies `Q` annihilates `f`), the factorization `X^(2B) − 1 = (X^B − 1)(X^B + 1)`, antipodal period doubling (`x^B = −1 → x^(2B) = 1`), and the converse square-root-of-unity dichotomy. The root-order multiplicity analysis and actual band bridge remain unformalized.
