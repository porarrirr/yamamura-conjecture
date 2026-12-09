# Polynomial-degree logarithmic density via reciprocal-character curves

Refs #1, #2, #36, #37 and the uniform-window work. Primary role: mathematical research. Graph node target, exploration. Candidate, not Lean-verified; no route or target change.

## Claim and mathematical delta

Let P in Z[T] be any nonconstant polynomial with positive leading coefficient, of degree d>=1. Fix a residue a modulo 4 such that P(a)=1 mod 4. For positive integers t=a mod 4, discard finitely many t with P(t)<=1. For every fixed K>=1, the set of t for which disc(F_(P(t))) has fewer than K nonsquare local witnesses has relative logarithmic density zero (weight 1/t). In particular the rational-square discriminant exceptions have relative logarithmic density zero along **every fixed polynomial degree sequence**, restricted to P(t)=1 mod4. Combining the other mod-4 cases with the published results gives the corresponding Galois group conclusion whenever the polynomial values are positive. This strictly extends the type of parameterized conclusion of #36 (fixed even powers): density zero in the entire sequence of square roots need not imply density zero on a sparse polynomial subsequence such as n=(t^2+t+1)^2, n=(t^5+2t+1)^2, or n=4t^7+1.

## 1. Independent local computation (unramified suffices)

Let p>3 be prime, n=1 mod4, p not dividing n, q=p^e with e>=1 and 2q<=n<3q. Set G_n=1+X+...+X^(n-1), A=qF_n. Since F_n'=G_n and leading coefficient is 1/n,
D=disc(F_n)=n q^(-(n-1)) Res(G_n,A).
All A coefficients are p-integral and A mod p=(X+X^2/2)^q. Hence R=Res(G_n,A) reduces to Res(G_n,X+X^2/2)^q=2^(-(n-1))(1-(-2)^n)/3 in F_p. The algebraic resultant identity `Res(G,X+X²/2)=2^(-(n-1))G(-2)` is kernel-checked in `Yamamura.Research.QuadraticGeometricResultant`; coefficient reduction/instantiation is not. The resultant sign is positive since n is odd; G_n(0)=1 and G_n(-2)=(1-(-2)^n)/3. If this expression is nonzero, v_p(D)=-e(n-1) is even. The local quadratic character of its unit equals
chi_p(n) chi_p((1-(-2)^n)/3).
The factor 2^(-(n-1)) is a square, but must be retained in an exact residue comparison. Ramified and zero-residue cases are simply discarded in this proof.

## 2. Exponent primes and paired signs

Choose any sufficiently large prime r=1 mod 4d, with r not dividing the leading coefficient of P. N_r=(2^r+1)/3 is an integer congruent to 3 mod4, and 3 does not divide N_r since r>3 is prime (LTE or reduction mod9). Thus some prime divisor p_r is 3 mod4 and exceeds 3. The order of -2 in F_(p_r)^* is exactly r: the order divides r and cannot be one. Hence p_r=1 mod r, p_r>=2r+1, log p_r < r log 2. These primes are distinct for distinct r, and none can equal any chosen r' (their mod4 classes differ).

Write p=p_r and J(v)=chi_p((1-(-2)^v)/3) for v in F_r, interpreting exponent modulo r. Then J(0)=0 and J(v) in {+1,-1} otherwise. Because (-2)^v has odd order and p=3 mod4,
J(-v)=-J(v) for v!=0.

The new point is that both signs occur at a positive proportion of inputs to **any** fixed polynomial P, not just at a monomial image.

## 3. Finite-field curve lemma

Let r=1 mod 4d, r not dividing leading coefficient b, and work over F_r. The projective closure of P(X)+P(Y)=0 is defined by the homogenization of degree d. At infinity its equation is b(X^d+Y^d)=0. Since 2d divides r-1, choose eta in F_r with eta^d=-1. The point [eta:1:0] is rational and smooth: the partial derivative with respect to X there is bd eta^(d-1), nonzero. (For d=1 this is immediate.) A smooth point lies on a unique geometric irreducible component, of multiplicity one. Frobenius fixes this point and therefore the component, so the component descends to F_r and is absolutely irreducible. It is not the line at infinity (the leading homogeneous part is nonzero).

Let C denote its affine part, of degree D<=d. The standard Hasse-Weil affine plane-curve bound gives #C(F_r) >= r-O_d(sqrt(r)). One may use the conservative lower bound r-(d-1)(d-2)sqrt(r)-d^2 for r large: normalize the projective component, use genus <=(D-1)(D-2)/2, remove preimages of singular and infinite points, or use the standard singular affine curve estimate directly. Only the O_d(sqrt(r)) statement is needed. See S. R. Ghorpade, “Carlitz–Wan conjecture for permutation polynomials and Weil bound for curves over finite fields”, Finite Fields Appl. 54 (2018), 366–375 (https://www.math.iitb.ac.in/~srg/preprints/CarlitzWan_FFA-Nov2018.pdf), classical affine curve estimate.

At most d^2 pairs have P(x)=P(y)=0. Every remaining pair (x,y) has J(P(x))=-J(P(y)), both nonzero. Let C_r^+ and C_r^- be the sets of x mod r having the two signs. Each x has at most d partners y, since P retains degree d. Counting both coordinates of all these ordered pairs gives
2d min(|C_r^+|,|C_r^-|) >= r-O_d(sqrt(r)).
Thus for all sufficiently large r each sign has at least r/(4d) inputs. This argument does not assume P is a permutation, its value set is symmetric, or the whole curve is irreducible. Smoothness at infinity is the key to covering reducible and singular curves as well.

## 4. CRT removes the Legendre factor of n

For t mod p with P(t)!=0 mod p, choose the opposite sign C_r^+ or C_r^- to chi_p(P(t)). Each such t mod p admits >=r/(4d) residues mod r. Since p>r is large and P has at most d zeros modulo p (discard finitely many bad leading coefficients), the resulting set B_r modulo rp has density
beta_r=|B_r|/(rp) >= (1-d/p)/(4d) >= 1/(8d).
It certifies the local nonsquare when the second p-power band is active. The moduli rp for distinct r are pairwise coprime, and also coprime to 4. In particular no independence between P(t) mod p and P(t) mod r was assumed without CRT.

## 5. Logarithmic bands and the second moment

Write v=log t and b>0 for the leading coefficient. Since log P(t)=log b+d v+O_P(1/t), the band condition is, except for a set of bounded total harmonic weight for each fixed p,
(log b+d v)/log p mod 1 in [log 2/log p, log 3/log p).
Indeed replacing P(t) by bt^d shifts each sufficiently large geometric threshold t=(j p^e/b)^(1/d) (j=2,3) by O_P(1); the harmonic weights of these bounded intervals form a convergent geometric series. The eventual monotonicity of P and the finite starting cutoff e>=1 cause only bounded error.

For fixed p, the phase interval has length lambda_p=log(3/2)/log p. For distinct primes p,p', d/log p and d/log p' are rationally independent as a pair: an integer relation would force equality of nontrivial prime powers. The elementary Fourier integral for a nonzero integer frequency tends to zero in the average over v in [0,L]; approximating rectangle indicators gives one- and two-dimensional phase averages lambda_p and lambda_p lambda_p'. No higher-dimensional independence is needed.

For any fixed periodic indicator f of period M and mean rho, partial summation of the O(M) interval discrepancy gives sum_{A<=t<B} f(t)/t=rho log(B/A)+O(M/A) for A>=1. The model band intersections have geometric endpoints drawn from the two individual endpoint progressions, so the sum of reciprocal left endpoints is finite. Applying this estimate with periods 4rp and 4rp r'p' and with t=a mod4 gives after division by sum_{t<=T,t=a mod4} 1/t=(log T)/4+O(1):
E_log I_r -> alpha_r=beta_r lambda_p,
E_log I_r I_r' -> alpha_r alpha_r' for r!=r',
where I_r records the joint band and CRT witness. This controls actual integer inputs, not just continuous phases.

For a finite set J of exponent primes, S_J=sum I_r, mu=sum alpha_r. The limiting variance is sum alpha_r(1-alpha_r)<=mu. Thus Cauchy-Schwarz bounds the upper log density of S_J=0 by 1/(1+mu); for K fixed and mu>K the upper log density of S_J<K is <=mu/(mu-K)^2.

Since alpha_r >= log(3/2)/(8d r log 2) for sufficiently large r, and the sum of reciprocal primes r=1 mod4d diverges (Dirichlet/Mertens in fixed arithmetic progressions), mu is unbounded as J increases. Letting the finite set J exhaust these primes **after** the logarithmic limit proves the claim.

## 6. Limitations and handoff

This excludes positive logarithmic density of exceptions along any *fixed* polynomial sequence, not all individual degrees. An exceptional subsequence need not be polynomially parameterized or have positive log density. The curve bound is invoked as a classical theorem, not formalized here; formalizing it in Lean could be much heavier than the local resultant reduction. This is an independent mathematical candidate, not a formal result. The proof graph remains unchanged.

First formal goal: for p>3 and p not dividing n, n=1 mod4, q=p^e, 2q<=n<3q, prove the coefficient reduction/instantiation of the now-formalized resultant identity in F_p; then prove the reciprocal sign and smooth-rational-point component lemma, and state the exact needed Weil bound. For verification, run python3 Yamamura/Research/polynomial_degree_density.py (Python 3.13.5, SymPy 1.14.0), then on Lean-enabled checkout lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Lean/lake/elan absent locally; standard harness and Lean NOT RUN.

Finite checks: primes r<1200, r=1 mod4, p=kr+1 with k=2 mod4 and 2<=k<20000, p prime and (-2)^r=1 mod p; only compatible r=1 mod4d and twelve specified polynomials tested. 229 polynomial/prime pairs, 54188 reciprocal sign checks, 10 independent full polynomial modular resultant comparisons (1 singular, 4 nonresidue); 1.74s, peak RSS 128544 KiB. These are scoped consistency checks, not the analytic proof. No assertion is made about r where the bounded search did not find p.
