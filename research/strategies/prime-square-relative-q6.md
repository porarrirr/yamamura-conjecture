# A q^6 relative actual-norm congruence and reduced-ratio height cut

Refs #1 (target/exploration), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7545003293; #235/#251/#253/#255/#256/#276/#283/#284/#301/#304/#305/#307/#308/#309. Primary role: mathematical research. Prose candidate only.

Let q>=5 be prime, n=q^2, L=lcm(1,...,n), u=L/q^2, A=L F_n, U=Res(Phi_q,A), V=Res(Phi_(q^2),A). Both actual norms are positive odd q-units and the discriminant has squareclass [UV]. Write H=sum_{i=1}^{q-1} 1/i in Z_q. The new claim (refining #307's q^3 individual formulas) is the exact relative congruence

    V/U^q = 1 - 2 q^3 H (mod q^6).

In particular V/U^q=1 mod q^5 for all q>=5, and v_q(V/U^q-1)=5 whenever H is not 0 mod q^3 (a non-Wolstenholme prime). This is independent of lambda_q(u). The relative ratio has the same squareclass as UV, since q is odd. This does not by itself distinguish squares in Q_q.

## Proof

Put C=q^2 F_n, eta a primitive q-th root, z a primitive q^2-th root with z^q=eta, K=Q_q(eta), E=Q_q(z). Both extensions have their usual integral cyclotomic power bases. Let h(Y)=sum_{i=1}^{q-1}Y^i/i, and B(X)=1+sum_{1<=j<q^2, q not dividing j} X^j/j. Then
    C(z)=1+q h(eta)+q^2 B(z),
    C(eta)=1+q H+q^2 B(eta).
H is divisible by q^2 by the elementary Wolstenholme congruence: pair i with q-i and use sum i^-2=0 mod q. Moreover B(eta)=1 mod q by grouping each nonzero residue class, and S=sum_{j, q not dividing j}1/j=0 mod q^3: pairing j with q^2-j gives 2S=-q^2 sum j^-2 mod q^3, whose sum vanishes mod q. All traces below are integral.

Write tr=Tr_{K/Q_q}, Tr=Tr_{E/Q_q}. The power traces are tr(eta^a)=q-1 if q|a and -1 otherwise, and Tr(z^a)=q(q-1) if q^2|a, -q if q|a but q^2 does not divide a, and 0 otherwise. Consequently:
* tr(h)=-H; tr(h^2)=2H-H^2, using sum_i 1/(i(q-i))=2H/q.
* tr(h^j)=0 mod q for every positive integer j, by the power trace modulo q and H=0 mod q.
* tr(h^3)=0 mod q^2: tr(h^3)=q sum_{i+j+k=0 mod q}1/(ijk)-H^3; the sum modulo q vanishes by multiplication of all three indices by a unit t with t^3!=1 mod q (such a unit exists for every q>=5).
* tr(B(eta))=(q-1)-S, tr(B(eta)^2)=-1 mod q.
* Tr_{E/K} B(z)=q, so Tr(h^j B(z))=q tr(h^j).
* Tr(B(z)^2)=q(q-1) mod q^2: put Z=B-1; Tr Z=0, and the contribution Tr Z^2 modulo q^2 is -q times sum_{i+j=0 mod q}1/(ij), with i,j running through the nonmultiples of q below q^2. The latter sum vanishes mod q by grouping i,j into residue classes, each occurring q times. Every integral trace from E is divisible by q.

The q-adic logarithm on 1+q O satisfies log N=Tr log by multiplication of conjugates. Set N_1=N_{K/Q_q}C(eta), N_2=N_{E/Q_q}C(z). Since C(eta)-1 is divisible by q^2, expanding log to order 2 gives
    log N_1 = (q-1)qH + q^2(q-1) + q^4/2 (mod q^5).
Indeed cross terms of qH and q^2 B are divisible by q^5, and the trace of B^2 modulo q is -1.

For the upper norm use X=q h+q^2 B and log(1+X)=X-X^2/2+X^3/3-X^4/4 plus higher terms. Terms integral in q^5 O_E have trace divisible by q^6. For q=5 the term X^5/5 can have order four, but its trace modulo q^6 vanishes: X^5/5=q^4 h^5 mod q^5 and Tr(h^5)=q tr(h^5)=0 mod q^2. All other terms of degree >=5 have order >=5 for q>=5. Using the trace identities gives
    log N_2 = -q^2 H + q^3(q-1) - q^3 H - q^5(q-1)/2 (mod q^6).
For clarity, the term -q^3 H comes from -q^2 Tr(h^2)/2=-q^3(2H-H^2)/2; the term -q^5(q-1)/2 comes from -q^4 Tr(B^2)/2. The mixed term -q^3 Tr(hB), cubic h term, cubic mixed h^2B term and quartic h term all vanish mod q^6 by the displayed traces. Terms of degree >=5 as above also vanish.

Subtracting q log N_1 gives
    log(N_2/N_1^q) = -2 q^3 H (mod q^6).
The normalization powers cancel exactly, V/U^q=N_2/N_1^q. Exponentiating on 1+q Z_q proves the claimed congruence; the higher exponential terms vanish at this precision.

## Pointwise height obstruction

Let g=gcd(V,U^q), a=V/g, b=U^q/g. Then a,b are positive coprime odd integers and q-units. If UV is square, a=x^2 and b=y^2 for positive odd coprime integers x,y. The relative congruence implies
    x/y = +(1-q^3 H) or -(1-q^3 H) (mod q^6).
In particular q^5 divides x-y or x+y, since q does not divide 2xy. If a!=b the relevant multiple is nonzero, and is even (x and y odd), so its absolute value is at least 2q^5. Hence max(x,y)>q^5: equality would make one of x,y divisible by q. It follows that
    max(V,U^q)/g > q^10
whenever UV is square and V!=U^q. This is an unconditional pointwise sufficient criterion: if V!=U^q and max(V,U^q)<=q^10*g, the actual discriminant is nonsquare. For every non-Wolstenholme prime q>=5 the condition V!=U^q is automatic from the relative congruence. For those q the valuation of the selected x-y or x+y is exactly five. The gcd cut uses exact magnitudes, not an asserted bound on common odd support. It is not known to be satisfied for any new degree beyond existing certificates. No GRH assumption or auxiliary cyclotomic seed is used.

## Limits and verification

The q-adic square map is a bijection on 1+q Z_q, so this new congruence cannot alone force a quadratic obstruction. Neither it nor #305/#307 forces a nonlift prime to occur with odd valuation. Large split primes p=1 mod q^2 remain permitted in both norms; the height cut is not an upper bound on their odd-support mass and #301's GRH mass lower bound does not imply it. #283's constant gap and #308's density-zero exceptional set remain unresolved. The exact congruence is the delta, not a claim of universal coverage.

Local Python 3.13.5 / SymPy exact modular resultant comparisons q=5,7,11,13,17,19 passed, evaluating actual L F_n reduced in each monic cyclotomic quotient modulo q^6. Replay: python3 Yamamura/Research/check_prime_square_relative_q6.py. The checker is a transcription of the executed arithmetic; fresh checkout not run. Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareRelativeQ6`: kernel-reduced harmonic depth-two certificates, nonzero non-Wolstenholme digits, exact relative-ratio residue rows, depth-five consequences, and height-cut scale arithmetic. Integral power traces, trace-log expansion, cyclotomic resultant normalization, and the coprime prime-power divisibility height argument remain unformalized. Local verification: PASS exact Python/SymPy replay (six relative actual norm congruences modulo q^6); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). First remaining formal goal: integral power traces and trace-log expansion, or equivalent determinant/Newton-identity truncation; then the coprime prime-power divisibility height argument. Next: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No Target, Result, graph, route, verifier or STATUS changes. No formal/linked promotion. No full proof or refutation claimed.

## Concurrent review through #321

After submission, the latest PR metadata #310–#321 was retrieved (these PRs were not available at the initial check). In particular #311 independently proves a stronger mod-q^7 relative trace-log formula for q>=7; credit that prior concurrent result, and do not claim novelty for the overlapping mod-q^6 congruence. The q=5 treatment is an endpoint check, not a degree breakthrough. #318 already obtains a different fourth-digit orbit-weighted height and repeated-valuation constraint. The narrow remaining delta here is the explicit coprime reduced-ratio height cut max(V,U^q)>q^10*gcd(V,U^q) under square cancellation and unequal values, derived from the depth-five relative unit. #312 and #315 add Wieferich-depth and spectral/valuation constraints; none of these PR summaries establishes universal pointwise prime-square coverage. No claim of independent priority for the overlapping congruence. The height cut has not been demonstrated on a newly covered degree.

## Lean height input

`Yamamura.Research.PrimeSquareRelativeQ6` compiled and kernel-replayed clean (controlled harmonic/residue certificates). Additionally `Yamamura.Research.RelativeHeightInput` kernel-checks the height-cut arithmetic inputs: depth monotonicity `q^b ∣ x → q^a ∣ x` for `a ≤ b` (the `mod q^6 → mod q^5` reduction), nonzero multiples of `m` are at least `m`, congruent-but-unequal integers satisfy `m ≤ |a − b|` (the pointwise height-gap input), and the depth factorizations `q^10 = q^6·q^4` etc. The integral power traces, trace-log/Newton-identity truncation, and the actual norm congruence remain unformalized.
