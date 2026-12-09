# Triangular Stepanov capacity and actual complementary-cut collision exclusion

Refs #1 (target/exploration, scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550622003), #253/#254/#266/#279/#373/#395/#396/#397/#415/#416/#421. Primary role: mathematical research. Main base 00c744462ecc6345bdaab4d24841d3acf07b9029. Credit #266/#279 for the jet argument, differential operator and rectangular dimension budget. The distinct delta is replacing rectangular support in the two degree-n variables by a truncated triangle. Latest PR listing checked through #429; searches for triangular/total-degree Stepanov found no earlier such PR. No priority claim beyond this reviewed comparison.

## 1. Theorem (unconditional paper proof)
Let n>=4, p>n prime, K an algebraic closure of F_p, and f=c0+sum_{j=1}^n X^j/j. Let S consist of k distinct pairs (u,v) with v!=0. Count x!=0,1 satisfying (f(x),x^n) in S. For positive integers A,C,D, and T>=C-1, if AC<=n, D<=p and
    A[C(T+1)-C(C-1)/2] > k[AD+D(D-1)/2],
then the count is at most floor((A-1+nT)/D).

Proof. Choose auxiliary monomials X^a Z^b Y^c with 0<=a<A, 0<=c<C, b>=0, b+c<=T. Their count is A times the bracket on the left. Unlike the rectangular family of #279, their substitution degree is <=A-1+nT; the upper corner of the rectangle is removed and the freed degree budget is allocated to additional coefficients at lower c.

Substitution (X,Z,Y)=(X,X^n,f(X)) is injective on this space. Indeed take the smallest b with a nonzero coefficient g(X,Y); division by X^(nb) and reduction mod X^n would imply g(X,f(X))=0 mod X^n. The rectangular jet lemma from #266/#279 applies unchanged since deg_X g<A, deg_Y g<C, AC<=n. For completeness, substitute X=1-exp(-t) mod t^n; all denominators in these jets are units since p>n. Then f becomes c0+t mod t^n. An invertible triangular change of basis gives exp(-i t)t^j, 0<=i<A,0<=j<C. Their first AC derivatives at zero are the transpose of the Hermite interpolation matrix of polynomials of degree <AC at distinct points -i, with derivatives of orders j<C. This matrix is invertible by polynomial CRT for the ideals (z+i)^C and the invertibility of j!. Hence g cannot vanish mod X^n.

Use the operator L=X(1-X)partial_X+n(1-X)Z partial_Z+X(1-Z)partial_Y. Substitution intertwines L with X(1-X)d/dX because (1-X)f'=1-X^n. Each L iteration raises X-degree by at most one. Impose (L^j Psi)(X,v,u)=0 for each pair and 0<=j<D. There are at most k[AD+D(D-1)/2] homogeneous conditions; thus a nonzero Psi exists. Its substitution is nonzero as above. At each counted x all first D iterates vanish, and triangular ordinary derivative expansion and D<=p imply multiplicity >=D. Thus the degree bound follows.

## 2. Explicit improved parameters
For 1<=k<=floor(sqrt(n)), put h=floor((4kn)^(1/3)), A=floor(h^2/(4k)), C=h, D=2A, T=floor(3h/2)-1.
A>=1: h>=2 for k=1, h>=k+1 for k>=2 since n>=k^2 and (k+1)^3<=4k^3. For k>=2, (k+1)^2>=4k. T>=C-1. AC<=n, D<=h^2/(2k)<=2n/h<=n<p. The number of allowed (b,c) equals h^2 if h is odd and h^2+h/2 if h is even, so it is at least 4kA. Multiplying by A gives >=4kA^2>k(4A^2-A)=k[AD+D(D-1)/2].
Therefore
    K_triangle(n,k)=floor((A-1+nT)/(2A))
bounds the whole union. Uniformly for 1<=k<=sqrt(n), as n grows,
    K_triangle(n,k) <= (3/2^(2/3)+o(1))(kn)^(2/3).
Indeed h=(4kn)^(1/3)+O(1), A=h^2/(4k)+O(1) with relative rounding error tending uniformly to zero, T=(3/2)h+O(1). The constant 1.8898815748... is strictly below #279's 3/2^(1/3)=2.3811015779..., a factor 2^(-1/3). This is a strict improvement over that displayed rectangular theorem, not a claim of optimality among all auxiliary supports.

## 3. Actual global cut consequence
Use the actual A_n=L_n F_n, L_n=lcm(1,...,n), R_d=Res(Phi_d,A_n), d>1 dividing odd n. For p>n put f_d=ord_d(p). The distinct irreducible common factors of Phi_d and F_n mod p are separable, have degree f_d, and are disjoint across d. If a_d counts them, sum a_d f_d <= K_triangle(n,1). Thus any set of actual simultaneously supported conductors has sum f_d <= K_triangle(n,1), independent of their distinct lifting defects. For p>n any odd norm valuation requires f_d odd. Let B be a proper nonempty conductor block, and let K_B^> be the squarefree kernel of its actual norm product restricted to primes >n (equivalently the kernel of the #397/#416 compression after stripping <=n). If the full discriminant is square, each prime p|K_B^> has odd block parity on both sides. There must be d in B,e outside B with odd individual valuations, and hence
    f_d+f_e <= K_triangle(n,1).
Consequently K_B^> divides the radical of the product of actual cross tensor indices Z_de=|C_d tensor C_e|, restricted prime by prime to p>n with odd f_d,f_e and this new inequality (and any other valid #253/#254 capacity filters). This is because a common divisor p of both norm orders has nonzero tensor p-part. If any prime in the actual block kernel fails every eligible crossing, then it has odd full valuation and is an above-degree witness, independent of the outcome of small-prime tests. In the case all local tests through n are square, such a witness is precisely the required large-prime escape. This is a strict strengthening of the earlier geometric capacity filter for actual cuts, not a sufficient universal positivity claim.

Strict mixed-conductor arithmetic control: n=1349^2=1819801 in the third dyadic quarter k=20, p=23954881>n prime, d=19*71^2=95779, e=19^2*71=25631. ord_d(p)=22365, ord_e(p)=5985, both odd; common radical order 315, defects 71 and 19. Each individual (J+1)f<=n and the joint common-divisor budget (gcd(71,19)+1)*(22365+5985)<=n. Both orders are individually <=28141. The #279 displayed bound is 35528, but the new bound is 28141 < 28350=f_d+f_e. Hence p cannot divide both ACTUAL R_d and R_e. This strictly removes a possible cross edge from the old displayed geometric and coset bounds; it does not assert that either norm actually has p as a divisor, or that this degree is newly solved.

## 4. Verification and limits
Independent local Python 3.13.5/SymPy exact replay: 9,997 parameter cells, six explicitly constructed auxiliary nullvectors and exact gcd^D divisibility checks (one nonzero gcd), 219 independent direct finite-field polynomial gcds (four nonzero), and the mixed-conductor arithmetic control above all PASS. The committed checker is a transcription of the executed standalone code; fresh repository checkout replay NOT RUN. Lean 4.36.0 now compiles `Yamamura.Research.TriangularStepanovCapacity`: kernel-checked triangular count identities, strict arithmetic budget, exact hard mixed-conductor cut dimensions, and replay dimensions. Triangular finite-field interpolation, jets/differentiation, resultant bridge, and actual norm application remain unformalized. Local verification: PASS exact Python/SymPy checker (9,997 parameter cells, six auxiliary nullvector/gcd controls, 219 direct gcd controls, strict mixed-conductor cut); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (18254 build jobs plus kernel replay and audit). No Target/Result/graph/STATUS/route/workflow/verifier changes.

First remaining formal obligation: formalize the triangular basis dimension and reuse the #266/#279 jet and differential bridges. Replay:
    python3 Yamamura/Research/check_triangular_stepanov_capacity.py
    lake exe cache get
    lake env lean Yamamura/Research/TriangularStepanovCapacity.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First mathematical gap: show for EVERY residual hard n that an actual block kernel contains a prime whose crossing is forbidden, or otherwise force a negative local unit / odd full valuation. Small split-orbit pairs and entirely even actual columns survive this bound. Neither the existence of any odd kernel nor the required universal contradiction is established. No new solved degree, no GRH, no formal or linked promotion.

## Lean verification status

`Yamamura.Research.TriangularStepanovCapacity` now compiles under Lean 4.36 and is kernel-checked: even/odd triangle count identities, strict coefficient budget `k(4A²−A) < A·N` at multiplicity D = 2A, and hard-square cut dimensions (`28141 < 28350 ≤ 35528` strict separation at n = 1349²). Registered as graph node `triangular-stepanov-capacity-input`. Triangular basis, finite-field interpolation, and actual-norm bridges remain unformalized.
