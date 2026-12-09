# Direct three-digit seed reduction and the exceptional identity shell

Refs #1 (target/exploration), #261 (pure-root variation), #293/#309/#313 (all-depth and stabilized formulas), #329/#330/#333/#343. This is an explicit three-digit reduction to a single degree-m seed, not a replacement for the all-depth formulas. It covers a depth-two seed rejected by the two-digit test of #333.

Let p be odd, m odd with p∤m, r>=2, P=p^r, n=mP, h=floor(log_p m), and B=p^(r+h)F_n. Put J=p^h sum_{j=1}^m X^j/j. Work modulo X^m-1, and define the corrected tame scalar A modulo p³ by
```
h >= 1 : A(X) = J(X).
h = 0 and p>=5 : A(X) = J(X) - p² S_1(X) L_2(X^u) + [r=2] p²,
 S_1(X)=sum_{i=0}^{m-1} i X^i, L_2(X)=sum_{j=1}^{p-1} X^j/j²,
 u=p^(-1) mod m.
```
Let all the values A(t) on mth roots have valuation <=2. Write d=sum v_p(A(t)), v=v_p(A(1)), D=prod A(t)/p^d mod p, a=A(1)/p^v mod p (these are well-defined from the indicated precision). Then the actual rational discriminant has valuation and normalized unit
```
P*d - v - r*(n-2) - h*(n-1) + [h=0 and v=2] (2p^(r-1)-P);
(-1)^(n(n-1)/2) * m * D/a mod p.
```
The norm valuation and D can be computed by three Smith stages over Z/p³ in the tame cyclic group algebra. The size of its matrix is m, independent of r. In particular the result stabilizes for all even r>=4 whenever the seed meets the depth hypothesis.

## Denominator-layer proof

At x=eta*xi, eta^m=xi^P=1, set t=eta^P. The terms k divisible by P contribute exactly J(t). If h>=2 all other terms have valuation >=3. For h=1, only the layer k=p^(r-1)(ip+j), 0<=i<m, 1<=j<p, can contribute: it has weight p², and reducing the coefficient kills the wild twist and gives S_0(t) times the finite log at eta^(p^(r-1)). For eta!=1, S_0(t)=sum_{i=0}^{m-1}t^i=0; for eta=1 the finite log at 1 is zero mod p. Thus its valuation is >2 in both cases. These arguments include p=3 if h>=1.

At h=0, write omega=xi^(p^(r-1)) and y=eta^(p^(r-1))*omega. For eta!=1 the first residual layer is
`p sum_{j=1}^{p-1} y^j sum_{i=0}^{m-1} t^i/(ip+j)`.
Expand the inner reciprocal mod p². Its constant term S_0(t)/j vanishes exactly; the linear term is -p S_1(t)/j². After multiplication by p² we may replace the wild factor by 1 up to valuation >2. The resulting contribution is -p² S_1(t)L_2(t^u). In the second residual layer k=p^(r-2)(ip²+j) with p∤j, the weight is p² and reduction again contains S_0(t)=0. All remaining indices have weight at least p³. The constant term p^r supplies the displayed correction if r=2.

For eta=1 and xi of order less than P, omega=1. In the first residual layer the constant part p*m*H_(p-1) is divisible by p³ by the elementary Wolstenholme harmonic congruence; the reciprocal linear term is zero mod p³ by sum_{j=1}^{p-1} j^(-2)=0 mod p. The second layer reduces to m copies of a full unit reciprocal sum mod p², and its reduction mod p is zero. Therefore B(x) agrees with A(1) up to valuation >2. Here L_2(1)=0 mod p.

For eta=1 and xi primitive of order P, the same second-layer estimate applies, but the first layer begins with p*m*L_1(omega). For omega a primitive pth root, the linear term at omega=1 has coefficient p-1, since sum_{k=1}^{p-1} binom(k,j)/k = binom(p-1,j)/j for j>0. Its constant term H_(p-1) is divisible by p². Higher powers of omega-1 have strictly larger valuations than the linear term, and the reciprocal correction has valuation at least 2. Thus its leading valuation is 1+1/(p-1). For v<=1 it changes neither valuation nor residue of the seed. For v=2 it dominates: the primitive shell contributes valuation phi(P)+p^(r-1)=P and normalized residue 1. Indeed its leading term is p*m*(p-1)*(omega-1), the norm of omega-1 at level p is p, and powers of the fixed scalar have residue 1 after removing their p-factor. Ratios of actual values to their leading terms all reduce to 1 in the splitting field, hence the rational norm ratio reduces to 1. The predicted primitive shell from the scalar would have been 2 phi(P), also with residue 1. The difference is exactly 2p^(r-1)-P. The critical factor at x=1 is omitted, which gives -v and 1/a. Multiplying fibers and including the signed discriminant prefactor proves the result.

## Exact controls

- p=5,m=121,h=2: A(1)=100 mod 125, the successive Smith defect dimensions are (1,1,0), D=4, and mD/a=1 mod 5. Thus every even-r degree 121*5^r (r>=2) is locally square at 5. The degree 29,541,015,625 (r=12) lies in the hard quarter, and irrational rotation gives infinitely many such degrees. This resolves the depth-two seed that #333 did not classify, not a counterexample to Yamamura.
- For the pure-identity primitive correction, exact arithmetic in the Eisenstein basis xi-1 checks (p,m,r)=(11,7,3) and (43,29,2): the primitive leading weights are 1331 and 1849 when scaled by phi(P); the degree-one wild level retains integer valuation 2. These are local shell controls; neither m is square.
- Exact hosted V8 replay passed 3,720 corrected coefficients against direct aggregation of the original polynomial, eight Smith controls, and four identity shell checks independently in cyclic cyclotomic quotients. Reproduce `node Yamamura/Research/check_three_digit_ramified_seed.js`. Lean 4.36.0 now contains `Yamamura.Research.ThreeDigitRamifiedSeed`: kernel-reduced exact seed degree, hard-quarter inequalities, depth-two residue arithmetic, normalized Smith-unit residue, primitive-shell weights and totients, and the integer primitive correction difference. The inverse-Frobenius reciprocal-layer expansion, corrected scalar coefficient construction, Smith-stage computation, primitive identity norm, and all-depth actual bridge remain unformalized. Local verification: PASS hosted V8 replay (3720 corrected coefficients, eight Smith controls, four identity shell checks); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: inverse-Frobenius reciprocal-layer expansion, followed by the primitive identity norm. No Target/Result/graph/route/verifier changes; pointwise selection remains open.

## Lean reciprocal denominator input

`Yamamura.Research.ReciprocalDenominatorInput` kernel-checks the first formal goal inputs: the reciprocal denominator-layer expansion `(1−x)·∑x^i = 1` at nilpotents (`x^n = 0`), its cubic-precision specialization `(1−x)(1+x+x²) = 1` at `x³ = 0`, and the primitive identity shell vanishing of the geometric sum at primitive roots. Registered as graph node `reciprocal-denominator-input`. The inverse-Frobenius finite dilogarithm correction, exceptional shell accounting, and the p=5,m=121 depth-two assembly remain unformalized.
