# A symmetric Rédei mask on two actual conductor packets

Scope: [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
This note gives a pointwise, factorization-free sufficient test for an odd valuation of the **full** conductor product. It is a paper result, not a selected proof-graph route. In particular, the test is not asserted to return a negative sign on every residual root.

## Statement

Let A, B be distinct nontrivial odd quadratic fundamental discriminants. Put K=Q(sqrt(A)), L=Q(sqrt(B)), and write their integral generators as theta_D=(1+sqrt(D))/2. Suppose nonzero integers x,y,z satisfy x²=A y²+B z². Set

    delta=z(x+y sqrt(A)) in O_K,
    eta=2z(x+z sqrt(B)) in O_L.

Take nonzero algebraic integers alpha in O_K and beta in O_L, with both norms positive, and a positive integer C. Write alpha=g(a+b theta_A), beta=h(c+d theta_B) with coprime coefficient pairs and positive contents g,h. Put R=N_K(alpha/g), S=N_L(beta/h). For an integer M>0 let strip_M(U) be U with every prime dividing M removed to its full depth. Choose M=|2 A B y z C|, enlarged if delta or eta is rescaled by a square of nonunit rational. Write R'=strip_M(R), S'=strip_M(S) and delta=delta0+delta1 theta_A, eta=eta0+eta1 theta_B. Then

    J = Jacobi(b(delta0 b-delta1 a), R') *
        Jacobi(d(eta0 d-eta1 c), S')

is a sign in {+1,-1}. If N_K(alpha) N_L(beta) C is square, J=+1. If J=-1, there is an actual odd-valuation prime of the full product outside M. The single integer gcd U/gcd(U,M^bit_length(U)) implements strip_M (the power may be computed modulo U). Use the convention Jacobi(a,1)=1, even if a=0.

## Proof

The identities are

    N_K(delta)=B z^4,  N_L(eta)=4 A y² z²,
    delta eta=z²(x+y sqrt(A)+z sqrt(B))² in KL.

Fix an odd rational prime r outside M. If r divides R, primitivity of (a,b) implies b is not zero modulo r; otherwise a is nonzero and its norm cannot vanish. The root theta_A=-a/b mod r lies in F_r, so r splits in K (r does not divide A). Exactly one of the two prime ideals above r can divide alpha/g, again by primitivity. Consequently the Legendre character of delta at that root, raised to the depth v_r(R), gives exactly the r-part of the first Jacobi symbol. This follows by multiplying the evaluation by b², which is a nonzero square. The same holds in L; the two displayed norms make the evaluated delta and eta nonzero.

Suppose v_r(R)+v_r(S) is even. If both depths are even the local sign is +1. Otherwise they are both odd, so r splits in both K and L. The two roots selected by the primitive elements extend jointly to a homomorphism O_K[theta_B] → F_r: the two quadratic generators have independent minimal polynomials in the biquadratic compositum. At that pair of roots the identity for delta eta says their product is a nonzero square. This argument works for **either** orientation of each split root. Thus the r-part of the sign is +1 whenever that sum is even. Outside M, v_r(R)+v_r(S) and v_r(N_K(alpha) N_L(beta) C) have the same parity. A negative product therefore certifies genuine odd rational support outside all the removed primes.

## Retain sites in the unassigned packets

One can account for the complementary product instead of discarding its support. Now strip only the fixed bad primes (those dividing |2 A B y z|), obtaining R0 and S0. Put k=bit_length(C) and define

    C_R=gcd(C,R0^k),   C_S=gcd(C/C_R,S0^k).

These extract the entire depth of C at the good primes already supported by R0 or S0, assigning a shared prime to the R side. Replace the two denominators by R0 C_R and S0 C_S. If exactly one primitive norm meets r, the unique available character is raised to the full parity v_r(W). If both meet, the square identity identifies the characters, so the same conclusion holds no matter which side receives C's depth. If neither meets, this test makes no claim at r. Thus the revised sign detects actual odd support **even at a site where the unassigned factors also vanish**. All GCDs and powering can be done modulo the appropriate denominator; no list of the rational primes is needed.

## A limitation of the matching construction

For fixed K,L, these matched masks carry at most one non-rational square-class bit, modulo multiplying both by the same rational twist. Indeed if delta eta is square in KL, its relative norm to L shows N_K(delta) is a rational number which is square in L, so its rational square class is 1 or B. The same holds for N_L(eta), with A in place of B. If N_K(delta)=z0², either delta is rational or

    (delta+z0)² = (Tr_K(delta)+2z0) delta

writes delta as a square times a rational number r. Then eta/r is square in KL, so its class in L is 1 or A. In the second case change the common rational twist to r A, which does not change the twist class in K. Thus the square-norm case supplies only a common rational twist. Two pairs with nonsquare norms divide to a pair with square norms, proving the claim. Conversely the nonsquare case for delta yields a conic point by writing delta=x+y sqrt(A) and N_K(delta)=B z². This explains why merely duplicating matched masks in the same two fields cannot give an arbitrarily large supply of independent conditions. It does not constrain masks in different field pairs or with conductor-dependent labels.

## Apply to harmonic coefficients

For n=m² odd, let A_n=lcm(1,...,n)(1+sum_{j=1}^n X^j/j), and W=product_{d|n,d>1} N(A_n(zeta_d)). This is the full positive conductor product. Choose any disjoint collections of d divisible by |A| and |B|, respectively. For the first collection take the product of the relative norms to K, and for the second collection the relative norms to L. These are alpha and beta above. Leave every other conductor factor in C. The two discriminants may share ramified primes, which are already stripped from the test. Each relevant quadratic subfield is contained in Q(zeta_d) since its fundamental discriminant divides d. Norms of relative elements to Q are the original norms by the tower property. In particular a negative sign cannot be canceled by any of the unassigned packets. These can include conductors with any additional prime factor of m. If C=1 no unassigned conductor has to be evaluated.

This is different from demanding all the colliders be nonsquare or ruling out a pair of Hasse signs on the colliders. The detected contribution is a place of odd valuation in the full product. Main restrictions: existence of a suitable pair of discriminants with a conic point, the size of relative norm/content computations, and proving nontriviality on the actual coefficients uniformly. A positive sign is inconclusive. Varying assignments does not itself give a proof that one sign will be negative. No assertion either way about the strict-Q3 all-site exclusion follows.

## Small control

For (A,B)=(-3,13), choose (x,y,z)=(1,2,1), and use omega=(-1+sqrt(-3))/2 instead of theta_A. The pair can be replaced by delta=-3-4omega and eta=-theta_13: both have been sign-flipped and eta divided by the square 4, so the product remains a square and the bad-prime set is unchanged. In this basis the numerators are b(4a-3b) and cd.

Run `python3 Yamamura/Research/check_redei_conductor_parity.py` with python-flint 0.9.0. For n=1521 the pure 3-packet goes to K and all packets divisible by 13 go to L, so C=1. Exact replay gives (g,h)=(81,1); the primitive norms are already prime to 78. The two Jacobi signs are (-1,+1). This excludes a square full product even though the simple pure-3 packet gcd test and the local checks at 3 and 13 do not distinguish it. The signs were obtained with two different 13-adic norm product schedules; the replay uses cubic folding and exact degree-13 deflation of the wild orbit.

The replay also leaves the conductor 1521 unassigned. Its norm C has 2,047,960 bits; both support-saturated GCDs are 1 and the signs remain (-1,+1). A second overlap control multiplies the complementary input by the primitive norms so that the total becomes a square and checks that the corrected sign is +1.

The benchmark n=1521 is **outside** the strict third dyadic quartile and below the formal cutoff. The optional exponent-4 calculation targets n=13689; the full norm did not complete in our available memory, so no sign is claimed. The strict-Q3 degree n=441 is an exact blind control: with overlapping discriminants A=-3, B=21 and (x,y,z)=(3,2,1), the scaled masks are 5+4omega and 1+theta_21. All 324 permitted placements for the six eligible packets produce (+1,+1) after including complementary depths; the two pure-7 packets always remain in C. Run `python3 Yamamura/Research/check_redei_441.py`. The checker independently compares each projected absolute norm to an exact integer resultant. The exact strict-Q3 success control is n=3249=57² (3072≤3249<3584). Choose A=-3 and B=57 with the identity (7+8omega)(1+theta_57)=(3+4omega+theta_57)^2. Pure 3 packets go to K, the four mixed packets to L, and the pure 19 and 361 packets remain in C. The two projected elements have primitive content 1. The three pairwise GCDs among R, S and C are 1, and neither primitive norm is divisible by 2, 3 or 19. The corrected signs are (-1,+1), rejecting a square. The resulting W is locally square at both 3 and 19: the pure packet product residues are squares, while mixed packet norms reduce to even powers by ramified fibre multiplicity. Run `python3 Yamamura/Research/check_redei_3249.py`. This degree is independently covered by the earlier pure-packet GCD cut. None of the three anchors is a residual-degree resolution.

`Yamamura/Research/RedeiConductorMask.lean` directly passes Lean/Mathlib 4.36.0 with warnings as errors. It checks the square identity and the local even-depth sign implications, including complementary depths; it does not formalize quadratic ideal factorization, the full Jacobi-symbol bridge or the program output. Standard repository verifier: not run on this draft.
