# Complete square-exponent block telescoping and cyclic character cuts

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544820866; #231/#234/#235/#238/#239/#247/#253–#256/#283/#284/#289–#293/#300/#302/#306/#308/#309. Primary role: mathematical research. No claim of a complete proof, a new density estimate, or new individual degree coverage.

## Actual norm row (prior bridge)

For odd square n>1 let L=lcm(1,...,n), A=L F_n, R_d=Res(Phi_d,A), d>1 dividing n. These are positive nonzero integers by the prior unit-circle argument; the discriminant squareclass is [prod R_d]. Suppose p>=5, p=3 mod 4, 2p^e<=n<3p^e, e>=1, and z=-2 mod p has odd prime order r with r not dividing n. No assumption p∤n is needed. Use F_2-valued quadratic character lambda on nonzero residues.

As in #306, A mod p is u(X+X^2/2)^(p^e) with u=L/p^e a unit. For p-free d, Phi_d(z) is nonzero (all d-th roots have order dividing d), and lambda(R_d)=lambda(Phi_d(z)) because scalar and monomial factors contribute squares and Frobenius permutes the roots. For d=p^h t with p∤t, h>=1, reduction of Phi_d is Phi_t^phi(p^h) (also t=1); all roots are nonzeros distinct from z, and phi(p^h) is even. Hence these ramified columns are units of character zero. This uses #302's ramified factor argument, not new ramified valuation theory.

Put G=(Z/rZ)^*, and f(x)=lambda((z^x-1)/(z-1)) for x in G. Then f(1)=0 and f(-x)=f(x)+1 because z is a square and -1 is not. For a in G let T_a act by T_a f(x)=f(ax), Delta_a=1+T_a. All translations commute. Let m be the p-free part of n, and write m=prod_i q_i^E_i, E_i=2a_i. For d with support S nonempty, d=prod_(i in S) q_i^b_i, b_i>=1, the Mobius product gives the actual bit
    c_d = (prod_(i in S) T_(q_i)^(b_i-1) Delta_(q_i)) f(1).
The normalized factor z-1 cancels since S is nonempty. This is the #306 conductor identity in multiplicative coordinates.

## Theorem 1: aggregate endpoint identity, arbitrary residue components

For any nonempty support S, and arbitrary exponent intervals 1<=l_i<=u_i<=E_i, the character of the product of ALL actual factors with that support and these exponents is
    C_S(l,u) = (T_(prod q_i^(l_i-1)) prod_(i in S) Delta_(q_i^(u_i-l_i+1))) f(1).
In particular the entire support block B_S has character
    C_S = (prod_(i in S) Delta_(x_i)) f(1), x_i=q_i^E_i mod r.
Proof: in the group algebra over F_2,
    sum_(b=l)^u T_q^(b-1)(1+T_q) = T_q^(l-1)(1+T_q^(u-l+1)).
Distribute the product of the finite sums in the conductor identity. This is an equality of actual norm characters even if prime valuations collide in any number of factors. It does NOT assert that the block has zero valuation parity when its character is zero.

The distinction from #306 is important: that PR's cutoff uses residues of the individual primes q_i. Here the cutoff uses the endpoints q_i^(2a_i), allowing each q_i itself to have an arbitrary odd-order residue component.

For disjoint groups of prime indices, summing all support blocks inside a group, including the empty block f(1)=0, gives
    sum_(S subset I) C_S = f(prod_(i in I) x_i).
More generally the union of all blocks containing a fixed nonempty S and supported inside S union J, J disjoint from S, has bit
    (T_(prod_(i in J) x_i) prod_(i in S) Delta_(x_i)) f(1).
This follows from 1+Delta_x=T_x. Consequently cancellation of a chosen block can be tested against the whole complementary family without calculating the individual norm values.

## Theorem 2: mixed-component aggregate annihilation and sharp boundary

Let B=2^h be the 2-part of r-1 and M=B/2. Let H=<g> be the Sylow 2-subgroup of G (order B). On ALL functions on G put D=1+T_g. Then D^M f=1 by the antipodal identity (g^M=-1), and D^(M+1) f=0. This does not require the evaluation point or the remaining translations to lie in H.

If any endpoint x_i=1 then C_S=0. Otherwise let I be the subset of S with x_i in H, and W=sum_(i in I) B/ord(x_i). Write x_i=g^k_i for i in I. Since x_i is not identity, 0<k_i<B, and 1+T_g^k_i is D^(2^v2(k_i)) times a polynomial in T_g taking value 1 at T_g=1. This exponent equals B/ord(x_i). The remaining translations commute with D. It follows that:
* W>M implies C_S=0, even when arbitrary other endpoints lie outside H.
* W=M implies C_S=1 if I=S, and C_S=0 otherwise. Indeed the pure factors send f to the constant 1 and every additional difference annihilates constants.
* The same conclusions hold for the union of blocks with mandatory support S from Theorem 1, since a final translation fixes constants.
* For a square degree every endpoint in H is a square in G and therefore in H^2: decompose G=H x K with K of odd order; if q_i^E_i lies in H, its K-coordinate is trivial, and its H-coordinate is an even power. Thus each nonidentity endpoint in H has weight at least 2.

In particular, if all endpoints lie in H, every block with more than B/4 distinct primes is neutral. For B>=4 and exactly B/4 primes, the bit is 1 exactly when every endpoint has order B/2; otherwise it is 0. For B=2 all pure endpoints are identity. This is a strictly stronger cutoff for full exponent blocks than the individual-conductor weight cutoff. For arbitrary endpoints, the presence of more than B/4 nonidentity pure endpoints suffices to annihilate the block, irrespective of the other endpoints.

When B=4 and all endpoints are pure, all mixed blocks vanish. The full bit is the parity of the endpoints equal to -1. When B=8 and all endpoints are pure, only singleton and pair blocks can contribute. With k the count of endpoints of order four, the full bit is
    sum_i f(x_i) + binom(k,2) (mod 2).
The pair bit is 1 precisely for two order-four endpoints. For example r=41,p=83,B=8: 3^2 and 79^2 are both 9 mod 41 of order four; the full two-prime support block has bit 1, while the block obtained by also including 5 with exponent two has bit 0, despite its endpoint lying outside H. Also 5 has order with odd part five, but 5^10=-1 mod 41, so its complete exponent block is negative and all mixed blocks containing it are neutral. These are character-identity examples; do not assert the corresponding degrees are in Band 2.

## Corollary: exact forward and reverse cut at a fixed detector

If some x_i=1, every block containing i is neutral; if x_i=-1, its singleton block has bit 1 and every other block containing i is neutral, even with arbitrary residues of the other primes. Thus deleting that prime-power exponent from the conductor lattice preserves or flips the full row, respectively. This is an exact identity among actual factors for the FIXED n, not an identification of their integer values with norms for a different degree.

If the smaller degree m'=n/q_i^E_i>1 also lies in Band 2 for the same p (possibly at a different exponent), then the same actual bridge applies there, so its full local character equals the lower-block character at n. In this case the witness is preserved when x_i=1 and toggled when x_i=-1. Without the second band condition, this comparison with the actual discriminant at m' is unjustified. For p-power inflation itself see stronger #291–#293 and #309.

Let V be the matrix of valuation parities of the actual R_d and let w be the row of prime character bits (zero at p). Since all R_d are p-units, the full bit is w^T V 1. Any of the above exact odd-sum tests proves V 1≠0 and nonsquareness of the whole actual product, not merely independence of a subset. All signs together telescope to f(m mod r)=f(n mod r), because p≡1 mod r. The full-row test itself is already the prior Band-2 criterion. The new mathematical delta is the sharp block aggregation, including mixed odd components, and the precise conditions for deleting a block. No claim that it improves the pointwise coverage of the full-row criterion.

## Remaining obstruction

The proof is for every conductor configuration at a detector satisfying the stated Band-2/order conditions. There is no proof here that every prescribed hard-quarter square has such a detector with f(n mod r)=1, nor that other bands or ramified witnesses fill the complement. #294 in particular excludes bounded-size and bounded-band universal detector arguments; #255/#256 show collision constraints alone do not establish global nonsquareness. The finite-difference structure does not remove that selection gap. For the actual discriminant the first unresolved goal is a pointwise nonzero full row (or valuation parity) for every remaining n; no density argument substitutes for it. This applies to prime-power squares, two-prime squares and squares with more primes.

## Evidence and handoff

Hosted V8 replay of the committed checker passed 16,074 complete exponent-block comparisons, including 8,097 identity-endpoint neutral cases, 638 pure sharp boundaries, 1,832 above-boundary cases and 1,407 mixed-boundary cases. There were also 18 independent modular polynomial resultant comparisons for actual factors at eligible degrees n=121,225,3249 (the code skips singular r|n controls). No large integer resultant, ramified positive-depth test or universal enumeration is claimed.

Lean candidate contains abstract endpoint telescoping and commuting difference lemmas only. Lean/lake/elan unavailable; git ls-remote failed with DNS error; fresh checkout, Node CLI, cache, repository tests, Lean and verifier NOT RUN. First formal goal: compile the endpoint lemmas, extend to finite rectangular sums, then instantiate with ZMod 2 and the antipodal relation; next connect actual norm character bridge. Replay:
~~~sh
node Yamamura/Research/check_square_exponent_aggregate_cut.js
lake exe cache get
lake env lean Yamamura/Research/SquareExponentAggregateCut.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~
No Target/Result/graph/route/verifier changes or formal status promotion. Candidate only under AGENTS.md.

## Lean verification and nilpotence input

`Yamamura.Research.SquareExponentAggregateCut` compiled and kernel-replayed clean (endpoint telescoping and commuting differences). Additionally `Yamamura.Research.EndpointNilpotenceInput` kernel-checks the cyclic nilpotence inputs: block endpoint telescoping and full-period vanishing when `a^m = 1` (both the aggregate sum and the period endpoint difference collapse to zero). Registered as graph node `endpoint-nilpotence-input`. Finite rectangular sum extension and actual norm bridge instantiation remain unformalized.
