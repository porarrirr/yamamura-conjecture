# Ramified cyclotomic norm unit signs and witness inflation without a depth bound

Refs #1 (target, exploration), #117, #143, #202, #227, #257, #288, #291; scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544272441. Primary role: mathematical research. Prose candidate; not a universal proof.

## 1. Exact unit-character separation at primes dividing the degree

Let p be odd, n an odd square greater than one, n=p^a N with a>=1 and p not dividing N (a is even). Write e=floor(log_p n), Q=p^e F_n, and G_d=(X^d-1)/(X-1). Assume F_n separable, as supplied by the known irreducibility result. For x in Q_p^*, write u_p(x)=p^{-v_p(x)}x and lambda_p(x)=(u_p(x)/p), with the Legendre symbol of its unit reduction. Unlike the quadratic character of a Frobenius lift in a ramified quadratic extension, lambda_p is the unit-coordinate of the squareclass relative to the chosen uniformizer p.

**Theorem.** Put B=Res(G_N,Q) (B=1 for N=1). Then

    [disc(F_n)] = [B] [p]^J,
    lambda_p(disc(F_n)) = lambda_p(B),

where J is an integer whose parity is given by
    J = sum_{O} sum_{j=1}^a f_O k_{O,j}.
Here O ranges over all Frobenius orbits of mu_N including 1, f_O is its size, xi is a representative, eta_j is any primitive p^j-th root, and k_{O,j}=(p-1)p^{j-1} v_p(Q(xi eta_j)) is the normalized integral valuation in Q_p(xi,eta_j).

**Proof.** The derivative is G_n. The resultant/discriminant formula gives disc(F_n)=(-1)^{n(n-1)/2} n Res(G_n,F_n). Since n is an odd square, its prefactor and p^{e(n-1)} are rational squares; hence [disc(F_n)]=[Res(G_n,Q)]. Partition the critical roots uniquely as xi eta, xi^N=1, eta^{p^a}=1, excluding (1,1). The eta=1 factors give B. For each remaining orbit and j, U=Q_p(xi) is unramified of degree f_O, L=U(eta_j) is totally ramified of degree E=(p-1)p^{j-1}. This follows from the Eisenstein polynomial Phi_{p^j}(1+T) and unramified base change. Its uniformizer pi=1-eta_j has N_{L/U}(pi)=Phi_{p^j}(1)=p. If Q(xi eta_j)=pi^k u, then N_{L/U}(u) reduces to bar(u)^E: all L/U conjugates induce the identity on the residue field. E is even, so the unit norm is a square in U by Hensel. Consequently the orbit norm is [p]^{f_O k} over Q_p, since norms take squares to squares. Multiplication proves both identities. No regularity or critical depth assumption is needed, including at xi=1. This is a squareclass factorization of critical norms, not a claim that the ramified critical-root factors individually have even valuation. QED.

**Consequences.** A nonsquare unit coordinate of B supplies an odd local permutation irrespective of J: if v_p(B)+J is odd, use inertia; if it is even, the quadratic sign field is unramified and every Frobenius lift is odd. This avoids needing V4 independence and does not use Chebotarev. If N=1, Q reduces to X^{p^a}, so every critical evaluation is a unit, J=0, and the local group is even. In particular the prime q itself cannot witness degree q^2. This last consequence may overlap earlier local criteria.

## 2. Strengthening #291: no pure-root depth condition for a witness

Let N=b^2>1 be an odd square, p an odd prime not dividing N, e0=floor(log_p N), m=floor(N/p^e0). Define the harmonic polynomial h_m(X)=sum_{i=1}^m X^i/i over F_p, and rho=Res(G_N,h_m) in F_p. Assume rho is a nonzero quadratic nonresidue. Then for every r>=1, n=N p^{2r} has nonsquare discriminant over Q_p, and hence an odd rational Galois permutation. For n>=12 the known alternating-containment theorem gives S_n.

Indeed n has leading exponent e=e0+2r and same leading digit m. Q=p^e F_n reduces to h_m^{p^e} since only indices divisible by p^e survive. For every prime-to-p critical root xi other than 1, reduction gives a nonzero evaluation by rho !=0. Their product B is a unit reducing to rho^{p^e}=rho. The theorem gives lambda_p(disc(F_n))=-1 regardless of J. Thus there is no need to assume h_m(1)!=0 or any upper bound on the valuation of the scaled harmonic sum. This includes e0=0 (the harmonic seed is NOT the actual F_N, whose constant term survives when e0=0).

Compared with #291, this is weaker than full squareclass equality (J can be odd), but strictly removes the pure-root depth condition for the nonsquare conclusion. It is consistent with #291's n=7,p=3,r=1 counterexample to a claimed valuation formula; that example does not refute the unit-coordinate identity.

## 3. Explicit singular family

Take N=9, p=7129, e0=0, m=9. The prime p is certified by trial division. The rational harmonic sum is 7129/2520, so h_9(1)=0. The exact finite-field resultant rho=Res(G_9,h_9)=2860 mod 7129 satisfies rho^3564=-1 mod 7129. Hence every n=9*7129^(2r), r>=1, has nonsquare local discriminant at 7129, despite the leading geometric resultant vanishing after inflation. In particular n=457403769 lies in the third dyadic quarter (6*2^28 <= 4*n < 7*2^28). Infinitely many descendants lie there because 2 log_2(7129) is irrational and its rotation is dense. This is a parametric family, not a claim of new finite coverage relative to #250. The example is beyond the depth condition e0=0: the harmonic sum has valuation one.

## 4. Remaining obligation and verification

For an arbitrary prescribed square n=s^2, finding a divisor p of s whose p-free seed norm is a nonresidue is not proved; indeed it is impossible via this route for prime squares (N=1). This does not resolve the universal #288 prime-selection obligation. Primes not dividing n, and primes dividing n for which B has square unit coordinate, require further arguments. In particular the degree-25 witness 751 has not been generalized into a universal selection principle.

Exact arithmetic: Python 3.13.5 / SymPy 1.14.0, standalone equivalent checker passed 15 exact integer-resultant comparisons (including non-square odd n controls, since the norm lemma itself is valid for any odd n), the singular seed resultant and dyadic-quarter inequality. The checker does not compute the huge descendant's full resultant. Lean 4.36.0 now contains `Yamamura.Research.RamifiedCyclotomicUnitSign`: kernel-reduced exact harmonic numerator/denominator certificates, the seed-resultant nonresidue Euler certificate, hard-descendant scale inequalities, and replay dimensions. The even-degree totally ramified unit-norm square theorem, uniformizer norm identity, critical-resultant factorization, witness-inflation synthesis, and universal prime-selection obligation remain unformalized. Local verification: PASS exact Python/SymPy checker (15 exact resultant comparisons plus singular seed/quarter certificate); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No graph promotion; Target, Result, graph and verifier unchanged.

First formal goal: show that the norm of a unit in an even-degree totally ramified cyclotomic extension is a square, using the reduction of all conjugates and odd-residue-characteristic Hensel; then use N(1-eta)=p and the critical resultant bridge #117/#202. Next commands:

    python3 Yamamura/Research/check_ramified_cyclotomic_unit_sign.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

## Lean norm input

`Yamamura.Research.RamifiedUnitNormInput` kernel-checks the uniformizer norm value `Φ_{p^(k+1)}(1) = p` (the exact norm `N(1-ζ)`), the degree formula `φ(p^(k+1)) = p^k(p-1)`, its evenness for odd `p`, and the trivial even-degree norm sign `(-1)^φ = 1`. The Hensel residue argument for unit norm squareness and the critical-resultant factorization remain unformalized.
