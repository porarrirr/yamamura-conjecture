# A five-slot reciprocity equation and actual above-degree support

Refs #1 (exploration, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7560464825)), #381/#389 (parity matching), #462 (deep local signs), #465 (actual dyadic digit and cubic signed cut). Paper candidate. No proof of universal rational nonsquareness. The new datum is an oriented equation in F_16, not just a nonzero scalar contrast, and an exact subtraction of all below-degree contributions at n=641².

## 1. Actual projected value and five dyadic coordinates

Let odd n=s² be in Q3: if M is its highest power of 2, 6M<=4n<7M. For a prime q|n with q=1 mod 5 and 2 a fifth power mod q, let E be the degree-five subfield of Q(zeta_q). It is real and 2 splits. Put A_d=L F_n(zeta_d) for L=lcm(1,...,n), V_d=A_d overline(A_d), R_d=Norm_{K_d^+/Q} V_d. Form
~~~
T= product_(d|n,q|d) Norm_{K_d^+/E}(V_d)
   * product_(1<d|n,q∤d) R_d
~~~
as in #465. T is totally positive, and its rational norm has exactly the squareclass of the actual discriminant because [E:Q]=5 is odd. Label by sigma with cyclic class [a] in Gal(E/Q) and fix a place lambda_0 above 2; lambda_j=sigma^j lambda_0. Let eta be the period for the class 1. The mod-8 calculation of #465 applies to every such odd subfield; in the regular 2-adic residue representation its vector is
~~~
tau=((T-1)/4 mod lambda_j)_j
   = (1+[3]) product_(r prime|n, r!=3,q) (1+[r^(-1)]) eta .
~~~
The Gaussian periods are a basis of this representation over F_2. One way to see it: a binary relation vanishing at all five dyadic places implies the corresponding polynomial of degree at most q−1 and constant coefficient zero vanishes at every primitive q-th root modulo 2. Such a polynomial must be zero since the only possible nonzero multiple of Phi_q in that degree has constant coefficient 1. The augmenting quotient of the group ring is one-dimensional, and the other factor is F_2[X]/Phi_5(X)=F_16, since 2 has order four mod 5. In particular tau is nonzero exactly when [3] and each indicated [r] are nonidentity. Multiplication by nontrivial 1+[r] acts invertibly on F_16.

We only need an algebraic integer gamma of pure 2-power absolute norm whose dyadic valuation **parity** is (1,0,0,0,0), not an element whose ideal is literally an odd power of one prime. The latter requirement in #465 can be weakened: if a 2-unit has dyadic parity vector of odd weight that is not the constant vector, it is a unit of F_2[X]/(X^5−1). Multiply the conjugates indexed by its inverse in that ring, yielding parity (1,0,0,0,0). In the certificates below only a rotation is needed. Put gamma_j=sigma^j gamma.

## 2. Oriented F_16 reciprocity identity

For a split odd rational prime p choose a place P_0 in E and put P_i=sigma^i P_0. Let E_p(X)=sum_i e_i X^i, where e_i=v_(P_i)(T) mod2. Let C_p(X)=sum_i c_i X^i, where c_i is the quadratic nonresidue bit of the unit gamma mod P_i; gamma is a 2-unit. The exact equation, after reducing modulo Phi_5, is
~~~
tau(X) = sum_(p odd split in E) E_p(X) C_p(X^(-1))  in F_16 .
~~~
The product is unchanged by rotating the arbitrary prime label. This is a sum of full oriented columns, not a claim of equidistribution or independence of their supports.

Proof: apply [Hilbert reciprocity](https://www.jmilne.org/math/CourseNotes/CFT.pdf) to (T,gamma_j) for each j. At dyadic places T=1 mod4, so the symbol is the unramified quadratic character (class 5 if tau_i=1) evaluated on the valuation of gamma_j, giving bit tau_j. At real places T>0. At odd split p the bit is sum_i e_i c_(i−j), the j-th coefficient of the displayed product in the cyclic group ring. At an odd nonsplit p there is only one prime of E because E has prime degree including at its sole ramified prime q. The residue signs of all conjugate gamma_j agree there. Its contribution to the five equations is constant, hence disappears modulo Phi_5. All sums are finite since only odd valuations survive.

Let beta_j=gamma_j/gamma_(j+1). Their five dyadic parity vectors are the five edges of a 5-cycle, with only the relation that all add to zero. The product of the beta_j themselves is 1, so their squareclass span has exact rank four. The auxiliary field E(sqrt(beta_j):0<=j<5) is Galois over Q with group (C_2)^4 semidirect C_5; a complement exists by Cauchy's theorem, and the action is irreducible (the cyclic augmentation representation Phi_5, or its dual). It is unramified outside 2 and q. At split p the vector of ratio bits is the cyclic difference of c; its class in F_16 is nonzero iff C_p!=0. Thus a nonzero contribution in the displayed equation forces an actual prime with odd ideal support and involution Frobenius in this auxiliary field. There are three nontrivial involution classes, each a five-element orbit and each of density 1/16 by [Chebotarev](https://www.jmilne.org/math/CourseNotes/CFT.pdf). A fixed factor from cyclic difference changes the labeling of all three classes the same way; we use the original C_p class as label. None of these density statements replaces the pointwise identity.

If the rational discriminant is square, every E_p has even augmentation. A nonzero such column is of one of three types: two adjacent places, two non-adjacent places, or four places. Write H=<X> in F_16^*, A=1+X. Their multiplicative classes in F_16^*/H are A H, A² H, H respectively. The assertions follow by rotation, 1+X²=(1+X)², and 1+X+...+X^4=0. These classes are distinct since A^5=X+X^4!=1. Inversion of the coordinate X in C_p is the fourth-power Frobenius on F_16 and acts trivially on the quotient of order three. Thus, for example, if only one signed column can survive after accounting for known primes, its allowable auxiliary Frobenius class is fixed by its shape and the residual F_16 value. This does **not** force an odd rational valuation: several columns can still cancel or contribute in even shapes.

## 3. Exact 2-unit certificates and an above-degree example

Write gamma_raw=sum_i a_i eta_i in the period basis ordered by the class of 3 (which generates in every listed field). The multiplication matrix is computed by cyclotomic convolution on the q residue cosets; replace the constant term by minus the sum of all periods. Its determinant gives the exact norm. Five ring evaluation maps to F_2 and their uniquely compatible lifts to Z/2^m recover all dyadic valuations. The following raw rows verify pure 2-power norms and singleton parity; rotate the raw element so the odd slot is 0:
~~~
 q    a                       norm      dyadic valuations
151   [1,3,3,2,2]             -8         [0,0,0,2,1]
241   [4,3,3,3,3]             -32        [5,0,0,0,0]
251   [0,-2,-2,1,0]           -8192      [3,4,4,0,2]
571   [0,-1,-2,1,0]           2097152    [12,0,6,0,3]
641   [1,-2,-2,-3,2]          8192       [0,4,8,0,1]
~~~
For each q these give signed classes at infinitely many Q3 exponents n=q^(2a), by irrational rotation of 2 log_2 q and the nonidentity class of 3. The explicit formulas also apply to composites satisfying the stated nonresidue conditions.

At actual Q3 n=641²=410881, the oriented tau is 1+X. To separate above-degree contributions, every odd p<=n splitting in this E with nontrivial ord_q(p) has even residue degree in K_q and K_(q²): the split-E subgroup has size 128, and the order upstairs is a multiple of the order downstairs. Since the projected factor is Norm_{K_d/E}(A_d), its parity coordinates there vanish. Thus only primes p=1 mod641 enter; the ramified prime and the nonsplit primes contribute nothing to the projected equation. For p=1 mod641 with p<n the upper conductor q² has residue degree q (since the lift order cannot be 1), but the leading band digit m=floor(n/p) is <q, with e=1. The reduction of p F_n has no roots among the upper-conductor ones by the degree of its nonzero seed after taking Frobenius. For the lower conductor, evaluate the seed on all 640 primitive roots for each of the 49 eligible primes. There are two zeros and each has exact depth one:
~~~
 p       root mod p    Band     p F_n(root lift) mod p²    F_16 column
3847        2417        106         907892                X + X²
139739    139737          2         5780443474           1+X+X²
~~~
The exact lift is the unique q-th root lift mod p²; the checker sums p F_n modulo p², treating multiples of p separately. The character row comes from the explicit 2-unit above on the five residue embeddings. Other conductors and other residue roots at these two primes have no odd contribution. Hence the full below-degree sum of the oriented columns is 1, leaving the nonzero residual X. **Some actual rational prime p>641² has an odd projected ideal and involution Frobenius**, unconditionally. This does not say its rational valuation is odd; in this specific degree the two known below-degree valuations already are rational odd witnesses, independently of the above-degree claim. The residual only proves existence of an above-degree signed column, without identifying the prime.

## Verification and handoff

Replay `node Yamamura/Research/check_quintic_dyadic_five_slot.js`. Hosted V8 exact replay passed for five multiplication determinants, dyadic lifts and label rows, all 225 nonzero oriented finite-field product checks, 31,360 actual Band-root evaluations and the two full lifts. Node CLI, Lean 4.36, cache, fresh checkout, project tests and verifier NOT RUN. First formal goals: the cyclic convolution/relabeling property and the exact three F_16 support classes, then connect the dyadic/Hilbert interpretation. The unresolved pointwise obstruction is still cancellation between two or four odd places at a rational prime.

## Lean verification status

`Yamamura.Research.QuinticDyadicFiveSlot` compiles under Lean 4.36 and is kernel-checked: cyclic convolution rotation invariance `∑ f(x−s)g(x) = ∑ f(x)g(x+s)` — the tau rotation invariance core, exact order certificates at 151 (ord 15, cube order 5, fifth order 3 — the C3×C5 type split), and exact Q3 dyadic constants 641²=410881. Registered as graph node `quintic-dyadic-five-slot-input`. Dyadic lifting and Hilbert reciprocity bridges remain unformalized.
