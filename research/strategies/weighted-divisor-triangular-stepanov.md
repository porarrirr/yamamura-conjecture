# Weighted triangular divisor capacity for actual above-degree norm cancellation

Refs #1 (scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550819301), #253/#254/#266/#279/#395/#396/#397/#402/#421/#430/#431/#432/#434/#437. Mathematical research, exploratory target. Concurrent #430/#434 already establish triangular support at full degree; #432 establishes divisor-adaptive rectangular support. The distinct delta is the **weighted triangular support on every divisor sublattice, retaining the actual degree-n polynomial**, and its strictly improved above-degree cut exclusion. No priority claim for the separate ingredients, no new solved degree or universal witness claim.

## Theorem (prose proof)

Let n>=2, p>n prime, h|n, h>=2, m=n/h, and f(X)=c0+sum_(i=1)^n X^i/i over an algebraic closure of F_p. Put G_h=(X^h-1)/(X-1). For positive integers A,C,D and integer T>=m(C-1), assume

    AC<=h, D<=p,
    A[C(T+1)-m C(C-1)/2] > AD+D(D-1)/2.

Then

    deg gcd(f,G_h) <= floor((A-1+hT)/D).                 (1)

Use the monomials X^a Z^b Y^c with 0<=a<A, 0<=c<C, 0<=b<=T-mc. Their count is exactly the displayed left-hand side and after substituting Z=X^h,Y=f(X) their degrees are at most A-1+hT. This is a weighted triangle rather than the rectangle in #432 or the unweighted triangle in #430/#434.

Nonvanishing: for nonzero g(X,Y) of separate degrees <A,<C, g(X,f(X)) is nonzero modulo X^h. Indeed the invertible truncated substitution X=1-exp(-t) gives f(X)=c0+t modulo t^h. Changing the X basis to powers of 1-X and Y basis to powers of Y-c0 gives exp(-it)t^j, i<A,j<C. The first AC derivative jets form the transpose of the Hermite evaluation map for polynomials of degree <AC at the distinct points -i with derivative orders j<C. It is invertible by polynomial CRT modulo the coprime ideals (Z+i)^C; factorials are invertible as AC<=h<p. This proves the required injectivity, including for a subset of the rectangular monomials. For nonzero Psi(X,Z,Y), take the least b with nonzero g_b(X,Y), divide the substituted polynomial by X^(hb) and reduce modulo X^h; injectivity proves nonvanishing.

The operator

    L=X(1-X) partial_X + h(1-X) Z partial_Z + X(1-Z^m) partial_Y

intertwines substitution with X(1-X)d/dX because (1-X)f'=1-X^n. Each application raises X-degree by at most one, irrespective of Z-degree growth. Impose (L^j Psi)(X,1,0)=0 as polynomial identities for 0<=j<D. There are at most AD+D(D-1)/2 homogeneous equations, so the dimension inequality supplies a nonzero solution. At every nonidentity h-th root x with f(x)=0 the first D iterates vanish. Since x(1-x)!=0, triangular ordinary derivative expansion implies all ordinary derivatives of orders <D vanish, and factorials are units because D<=p. Each such x has multiplicity at least D in the nonzero substituted polynomial. Its degree bound gives (1). The argument counts all geometric roots, not only F_p-rational ones. QED.

## Explicit uniform parameters and improvement

Let u=floor((h/(2m))^(1/3)). If u>=1 choose

    A=m u^2, C=2u, T=3mu-1, D=2A.

AC=2mu^3<=h, D<=h<=n<p, and T>=m(C-1). The monomial count is A*m*(4u^2+u)=4A^2+A*m*u, strictly greater than 4A^2-A=AD+D(D-1)/2. Define K_w(n,h) as the minimum of h-1 and floor((A-1+hT)/D) for these parameters, or simply h-1 when u=0. One may also minimize over all admissible weighted parameters or intersect with other valid bounds.

Uniformly along h/sqrt(n) -> infinity, u=(h^2/(2n))^(1/3)+O(1) tends to infinity. Consequently

    K_w(n,h) <= (3/2^(2/3)+o(1)) (nh)^(1/3).

Indeed the leading ratio is 3h/(2u), with relative error tending to zero. This improves the displayed #432 rectangular asymptotic constant 3/2^(1/3) by a factor 2^(-1/3); for h=n it specializes to the concurrent #430/#434 bound. No dominance over every finite parameter optimization or unrelated support bound is claimed.

## All-prime actual cut theorem

Fix odd square n=s^2>1, L_n=lcm(1,...,n), A_n=L_n F_n and R_d=Res(Phi_d,A_n)>0 for d>1 dividing n, the actual integral cyclotomic norms. As in #396/#397 the discriminant squareclass is [prod R_d] (the scalar n L_n^(1-n) is square; sign positive). For every p>n, L_n is a unit and the cyclotomic polynomials are separable and disjoint. Let a_d(p) count distinct common irreducible factors of F_n mod p and Phi_d mod p, and f_d=ord_d(p). By (1) simultaneously for every h|n,h>1,

    sum_(d|h,d>1) a_d(p) f_d <= K_w(n,h).                 (2)

The valuation v_p(R_d) is a multiple of f_d, so each odd-support d has f_d odd and contributes at least f_d to (2). This is an actual constraint on all above-degree primes and all divisor cuts; no varying-degree prime distribution is involved.

For any partition U,V of the conductors, let K be the canonical positive squarefree kernel of prod_(d in U) R_d restricted to primes p>n. If every above-degree total valuation is even, every p|K belongs to an odd-support pair d in U,e in V. In particular

    f_d, f_e odd,
    f_d+f_e <= K_w(n,lcm(d,e)),
    f_d <= K_w(n,d), f_e <= K_w(n,e).                      (3)

These are necessary in addition to the #253/#254 coset capacities and all simultaneous restrictions (2). Therefore a p|K for which no such pair is eligible is an actual odd discriminant valuation witness. This remains valid replacing the U block product by #397's cut energy or #402's alternating Smith representative, which preserve valuation parity. If all small primes are locally square as tested by #396, this certifies a witness strictly beyond n.

For an aggregate relaxation let S be the subset of (Z/nZ)^* whose residue orders admit a pair (3), also imposing any other necessary residue-order restrictions. Every p|K lies in S under total evenness. Hence K mod n lies in S^j for j=omega(K), and in the union of S^j for 0<=j<=floor(log_(n+1) K). A violation certifies an actual above-degree odd valuation. This is a two-sided divisor-sensitive input to the order/path packing of #431/#437, not a claim of priority for product-set reasoning or superiority to fully factored tests. K is the actual canonical kernel, not an arbitrary representative; computing it may require factorization. K=1 always passes, so no proof of universal positivity is claimed.

## Strict actual support exclusion

Take q=67, r=1229, s=82343, n=s^2=6780369649 in third dyadic quarter k=32; h=q^2 r=5516981 and prime p=78094984867>n. Exact trial division and modular orders give

    ord_(qr)(p)=10131, ord_h(p)=678777 (odd),
    h/gcd(h,p^10131-1)=67,
    (67+1)*678777 <= n.

Thus the earlier #253 individual and common-defect variants of #254 do not exclude this support. #432's explicit rectangular divisor bound is 794350, and the full-degree weighted bound is 6769838. But the proper-divisor weighted parameters u=13, A=207701,C=26,T=47930,D=415402 yield

    K_w(n,h)=636561 < ord_h(p)=678777.

Therefore p does NOT divide the actual R_h, although it passes both displayed prior bounds. This is a strict support exclusion at a degree beyond #399's checked prefix, NOT a proof of discriminant nonsquareness at that degree and not a claim that all previous independent filters pass.

## Verification and handoff

Independent local Python 3.13.5/SymPy 1.14.0 PASS: 2472 parameter cells; ten explicit auxiliary nullspace/substitution and gcd^D divisibility checks (five with nonempty proper-divisor actual gcds); exact trial division primality, modular order and strict separation checks. The checker reconstructs L on monomials, obtains a nonzero nullvector by modular row reduction, substitutes the original degree-n polynomial, and independently compares with the direct polynomial gcd. The very large norm in the strict example is not evaluated. The five positive controls were executed separately and combined into the committed checker. Lean 4.36.0 now compiles `Yamamura.Research.WeightedDivisorTriangleBudget`, whose kernel-checked `strictBudget` proves the elementary weighted monomial-dimension inequality; added kernel-reduced exact hard-support dimensions and replay dimensions. Hermite jets, the weighted finite-field basis, substitution/multiplicity argument, resultant bridge, and actual norm application remain unformalized. Local verification: PASS exact Python/SymPy checker (2472 parameter cells, ten auxiliary controls including five positive proper-divisor gcds, strict support exclusion); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (18254 build jobs plus kernel replay and audit). Draft per AGENTS.md.

First remaining formal goal: formalize Hermite jets, the weighted basis count, substitution and multiplicity, and (2). Replay:

    python3 Yamamura/Research/check_weighted_divisor_stepanov.py
    lake exe cache get
    lake env lean Yamamura/Research/WeightedDivisorTriangleBudget.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First mathematical gap: for every residual hard square, prove a nonempty actual odd-support cut whose kernel violates the joint constraints (or another local witness). All-even actual kernels and sparse split-prime collisions remain; no uniform existence, no GRH claim, no density inference. No Target, Result, graph, STATUS, route, workflow or verifier changes.

## Lean verification status

`Yamamura.Research.WeightedDivisorTriangleBudget` now compiles under Lean 4.36 and is kernel-checked: twice the strict weighted monomial dimension inequality (the triangular support count), and strict hard exclusion dimensions `636561 < 678777 ≤ 794350` at s = 82343. Registered as graph node `weighted-divisor-triangle-input`. Hermite jets, weighted support, and actual resultant bridges remain unformalized.
