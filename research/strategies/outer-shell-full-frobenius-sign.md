# Full Frobenius characters of outer Newton shells

Refs #1 (target, exploration), #117/#132/#143/#202/#232/#236/#237/#242/#243/#248/#249/#257/#280/#282/#285/#286/#288, concurrent #289–#291. Scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544272919. Primary role: mathematical research. Prose proof candidate independent of unmerged Lean modules; no change to Target, Result, proof graph, route or verifier.

## 1. Full shell squareclass (not just inertia)

Let F=1+sum_{j=1}^n X^j/j, G=F', p>=5 prime, p not dividing odd n, e>=1, Q=p^e F. Let z be a nonidentity nth root of unity in the unramified field L=Q_p(z), with residue degree f. Suppose its reduction is a simple root of the leading harmonic polynomial H_m, m=floor(n/p^e), with k=v_p(Q(z))>=1. Assume the nonzero coefficient hypotheses for the staircase Newton polygon in #288 Theorem 2B. Put g=G'(z)=n/(z(z-1)), a unit. Factor Q(z+T)=U(T)P(T) with U(0) a unit and P monic of degree p^e whose roots all have positive valuation, by Hensel's lemma (ordinary nonmonic Hensel factorization, since P is monic and its residual factor is coprime to the remaining factor). Every shell cut by a distinct Newton slope is Galois-invariant over L, hence its monic factor belongs to L[T]. It has integral coefficients since its roots are integral.

**Theorem A.** For every outer shell P_r of degree D=p^r(p-1), r>=1, corresponding to root valuation 1/D, its full relative discriminant class is
\[
[\operatorname{disc}(P_r)]=[(-1)^{(p-1)/2}]\quad\text{in } L^\times/L^{\times2}.
\]
In particular inertia acts evenly, but Frobenius of L is odd precisely when p=3 mod 4 and f is odd.

Proof. Let gamma run over roots of P_r, and put I=p^r, the number of roots of P strictly inside this shell (greater valuation). Let P_< and P_> denote the products of inner and outer factors. Since the critical point is simple with g a unit,
\[
Q'(z+\gamma)=p^e G(z+\gamma)=p^e g\gamma(1+\text{positive valuation}).
\]
Here Q'(z+T) is the derivative of Q evaluated at z+T. By differentiating the factorization at gamma,
\[
 P_r'(\gamma)=\frac{p^e g}{U(0)P_>(0)}\gamma^{1-I}(1+\text{positive valuation}).
\]
Indeed U(gamma)/U(0) reduces to 1, P_>(gamma)/P_>(0) reduces to 1 (each outer root has smaller valuation), and P_<(gamma)/gamma^I reduces to 1. The product of the error factors over all gamma belongs to 1+maximal ideal of L, as the product and the explicit leading expression are Galois-invariant. Such a unit is square by Hensel's lemma at odd p. Thus
\[
[\prod_\gamma P_r'(\gamma)]=
\left[\left(\frac{p^e g}{U(0)P_>(0)}\right)^D
\left(\prod_\gamma\gamma\right)^{1-I}\right]=[1]
\]
because D is even and I is odd. Multiplying by the monic discriminant sign gives (-1)^{D(D-1)/2}=(-1)^{D/2}=(-1)^{(p-1)/2}. This computes the **unit** as well as valuation parity; it does not follow just from the even valuation formula of #288. Since L is unramified of residue field size p^f, -1 is nonsquare exactly when p=3 mod4 and f odd. QED.

**Theorem B (inner block and deep remainder).** For a shallow depth 1<=k<=e, let s=e+1-k. The inner factor B of degree d=p^s has relative class
\[
[\operatorname{disc}(B)]=[(-1)^{(d+1)/2}g F(z)].
\]
For deep depth k>=e+1, the combined innermost block B consists of the deep pair and the p-2 tame roots (d=p); the same formula holds with d=p. In the deep case the tame factor's class is exactly
\[
[\operatorname{disc}(P_{\rm tame})]=[2(-1)^{(p-1)/2}].
\]
Consequently the entire complementary part *within this single critical cluster*, of degree p^e-2, has relative class [2(-1)^{e(p-1)/2}].

Proof. For every root gamma of the innermost block, all roots outside B are farther from z, hence B'(gamma)/(p^e g gamma/(U(0)P_>(0))) is a principal unit. The same product argument with d odd yields [prod B'(gamma)]=[-p^e g Q(z)]=[-g F(z)], using prod gamma=-B(0) and Q(z)=U(0)P_>(0)B(0). Multiply by (-1)^{d(d-1)/2}. In the deep regime #257's two-root disk gives the pair class [-F(z)/A_z] with A_z=g/2. Multiplicativity of discriminant classes for monic factors (the cross resultant is squared) gives the tame class [(-1)^{(p-1)/2}g A_z]=[2(-1)^{(p-1)/2}]. Alternatively the tame factor is Eisenstein of degree p-2, with derivative dominated by (p-2)T^{p-3}; its norm gives the same answer. Multiply by the e-1 outer factors of Theorem A. This does not include other critical or regular clusters or the roots of negative valuation. QED.

## 2. Descent across Frobenius orbits

For a shell of d roots over L and its f conjugate shells over Q_p, the sign on their union is the product of the internal signs times the dth power of the sign of the permutation of blocks. This can be checked directly by fixing an ordering within each block; permuting two blocks of size d has sign (-1)^d. Equivalently the discriminant class of the product of the f conjugate monic shell factors is
\[
 [\operatorname{disc}(\text{union})]=
 [\operatorname{disc}(L/\mathbb Q_p)^d\,N_{L/\mathbb Q_p}(\operatorname{disc}(\text{shell}))].
\]
For the identity, label each root block and use the discriminant of an integral primitive element of the unramified field to represent the sign on blocks; products of block Vandermondes transform by the norm character (up to the fixed block sign). The unit class of disc(L/Q_p) is the unramified character of parity f-1. For the formulas below one can instead compute directly with a Frobenius lift: it cycles the f blocks and its fth power acts inside a block as a Frobenius lift over L. Inertia does not permute blocks.

Thus for an outer shell orbit (d even) all inertia is even and **every Frobenius lift** has sign
\[
(-1)^{f(p-1)/2}.
\]
For the deep cluster's complementary part (d=p^e-2 odd), all inertia is even and every Frobenius lift has sign
\[
(-1)^{f-1}\left(\frac{2(-1)^{e(p-1)/2}}p\right)^f.
\]
For shallow singular clusters there are k-1 outer shells, contributing the explicit Frobenius sign (-1)^{f(k-1)(p-1)/2}; the inner block accounts for the remaining sign and may ramify. Thus it is incorrect to discard the outer shells from the **full** complementary character just because their inertia signs are even. Even if individual relative shell characters are trivial over L, odd block-size permutations in descent may still give a sign.

## 3. A stricter V4 obstruction for prime-square degrees

**Theorem C.** Let n=q^2 for q odd prime and p odd. Use the invariant deep/complement partition and its characters S,T from #257, including the stated p=3 threshold.
* For p != q with even ord_q(p), both S and T are unramified squareclasses (trivial allowed). Their joint image has order at most 2 and cannot be V4. This strengthens #288's obstruction for the **total** inertia to separate inertia triviality of the two characters.
* At p=q the whole local sign is trivial and the deep set is empty.
* Hence the upper natural density (among rational primes) of primes admitting genuine V4 decoupling for n=q^2 is at most 2^{-v_2(q-1)}. This does not assert any of those eligible primes is a witness.

Proof. For p!=q every nonidentity critical center has Frobenius orbit degree ord_q(p) or ord_{q^2}(p), of the same parity. If even, the invariant deep set is a union of even-degree unramified orbits. The valuation of F(z) is constant on each orbit and integral; A_z is a unit. Therefore v_p(S) is even. Likewise v_p(T) is even by its exact product formula (n is a p-unit). Both characters factor through the cyclic unramified quotient, so the joint image cannot have order four. At q, normalize Q=q^2 F_{q^2}; Q mod q=X^{q^2}. All critical roots reduce to 1, so Q(z) is a unit congruent to 1, and v_q(F(z))=-2. No deep center qualifies. The discriminant squareclass equals the class of product Q(z), since n is square, the rational sign factor is +1, and q^{-2(n-1)} is square. That product is a rational q-adic unit congruent to 1 and is square. The density bound follows by counting the odd-order subgroup in (Z/qZ)^* and Dirichlet's theorem. QED.

The first part applies more generally to any odd square n at p not dividing n where all nonidentity critical orbit degrees are even (equivalently all ord_q(p) are even for prime divisors q of n). For good primes p>n>=5 there is a further simplification: every critical value is integral and the complement's T is a unit since all centers of positive valuation are deep; a V4 action then requires a ramified deep character and a nontrivial unramified complement. In particular inertia cancellation at a good prime can give an odd Frobenius but cannot give V4. This explains the n=25,p=31 mechanism without asserting V4 there.

## 4. Arithmetic checks, scope and remaining obligation

The companion checker verifies exact integer discriminants of four synthetic Eisenstein outer models and six tame models; these models test the derivative dominance calculation, not a numerical factorization of F. It also verifies four actual critical-value depths and staircase coefficients, including (n,p)=(13225,11), n=115^2 in the hard quarter: m=9,e=3, gcd(H_9,X^n-1)=(X-3)(X-9) over F_11, and depths 1 and 2, respectively. Both are simple. The depth-2 cluster has an outer shell of degree 1210 and odd Frobenius sign, with even inertia; by #288 the two singular depths sum to 3, giving odd total inertia at this prime. This is a structural check of an already finitely covered degree, not new coverage. A deep test at (3005,11) has e=3,k=4 and verifies both required outer coefficients are nonzero. The checker verifies arithmetic premises and synthetic squareclasses, not the actual shell splitting fields.

Lean 4.36.0 now contains `Yamamura.Research.OuterShellFrobeniusSign`: kernel-reduced synthetic outer-shell degree/discriminant-valuation rows, character-digit controls, tame-model controls, actual critical quotient/depth data, the exact `n=13225` hard-quarter inequalities, singular-depth parity, and outer-shell degree data. The principal-unit product comparison, monic discriminant/orbit descent, full Frobenius character synthesis, and noncancellation obligations remain unformalized. Local verification: PASS exact Python/SymPy checker (`shell models, critical data, complete singular gcd at (13225,11)`); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No changes to verification infrastructure.

**Remaining mathematical obligation:** For each hard-quarter odd square, find an actual p with unequal full deep and complementary characters (or an independent odd permutation). The shell class computation does not ensure that the other components fail to cancel; the V4 bound restricts rather than guarantees the prime pool. For prime squares the global odd-inertia criterion of #237/#288 together with Theorem C requires p != q of odd order modulo q if the discriminant is nonsquare, not a proof that such a prime ramifies oddly. Dirichlet only counts the eligible primes, and using Chebotarev for odd permutations would presuppose the desired nontrivial global sign. The degree-25 prime 751 has no universal selection principle here. No proof of the conjecture, new universal witness existence, or graph promotion is claimed.

First unresolved formal goal: prove the principal-unit product comparison for a Newton shell using factorization over L and strict valuation inequalities, then connect to the monic discriminant formula and the orbit descent. First unresolved mathematical goal: a uniform noncancellation or prime-selection argument controlling the inner, regular, deep and complementary contributions simultaneously.

Next commands on a Lean 4.36.0 checkout:
python3 Yamamura/Research/check_outer_shell_sign.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py

## Lean sign input

`Yamamura.Research.ShellSignParityInput` kernel-checks the sign arithmetic inputs: parity reduction of `(-1)^a`, the self-inverse class multiplication `(-1)^a·(-1)^a = 1`, the shell-to-tame cancellation `[2(-1)^a]·[(-1)^a] = [2]`, and the even-exponent triviality for the complementary class. The principal-unit product comparison, monic discriminant descent, and uniform prime selection remain unformalized.
