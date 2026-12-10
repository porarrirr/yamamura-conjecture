# Geometric consistency of truncated Cauchy rows in a nonsplit leading band

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7579437019)), #102, #167, #550. This is a new obstruction in the split-base (\(f=1\)), nonsplit-total-order case, not a new proof of the relative Cauchy reduction. It treats primes \(p\le n\); #550 and the follow-up Hermite work treat primes above the degree.

## Exact arithmetic criterion

Let \(d\mid n\), \(p\nmid d\), \(p\) prime and \(p\le n\). Write \(b=\lfloor n/p^e\rfloor\), \(e=\lfloor\log_p n\rfloor\), so \(1\le b<p\). In the denominator-cleared logarithm modulo \(p\), only \(p^e\)-multiples occur, so a primitive \(d\)-th root \(x\) must annihilate \(H_b(X)=\sum_{k=1}^b X^k/k\) for \(p\mid R_d(n)\). The Frobenius power in this reduction does not change its zero set. Assume a relative power basis of length \(t>1\) over the base field \(K\), with \(y=x^t\in K^\times\). The main application has \(K=\mathbb F_p\), for example \(d=\ell^a\), \(t=\ell^{a-v_\ell(p-1)}\), and \(1\le v_\ell(p-1)<a\) for an odd \(\ell\). The descent also works in a larger finite base field when a relative power basis is given.

Put \(b=tq+r\), \(0\le r<t\). Group the powers in the basis \(x,x^2,\dots,x^t\). Vanishing of \(H_b(x)\) implies the following simultaneous equations, one for each \(i=1,\dots,t\):
\[
\sum_{j=0}^{q-1}\frac{y^j}{i+jt}
 + [i\le r]\frac{y^q}{i+qt}=0. \tag{1}
\]
All denominators of terms that occur are between \(1\) and \(b<p\). A singleton row settles \(q=0,1\); if \(t-r\ge q\) with \(q\ge2\), use a square Cauchy minor on the short rows; if \(r\ge q+1\), use a square Cauchy minor on the long rows. These minors are nonsingular by their Cauchy determinant and the same unit bounds. In particular \(b=t^2\) is excluded by the short rows. The remaining problem with \(b<t^2\) has \(2\le q<t\) and \(t-q<r\le q\).

Define \(D_q(X)=\prod_{j<q}(X+jt)\), and the clipped column
\[
a_i=[i\le r]\frac{D_q(i)}{i+qt},
\]
where the zero branch uses no denominator. Under (1) the unique polynomial \(Q\) of degree \(<q\) interpolating \(-a_i\) on the first \(q\) rows evaluates to \(-a_i\) on *all* \(t\) rows: it must be the cleared numerator for the weights \(y^j/y^q\). Thus:
1. Each \(q\)-th consecutive finite difference of the clipped column vanishes. Let \(A(t,b)\) be the gcd of their rational numerators.
2. Define \(w_j=Q(-jt)/D_q'(-jt)\). The pole evaluation kills all other terms, so \(w_j=y^{j-q}\). In particular \(w_{q-2}=w_{q-1}^2\). Let \(B(t,b)\) be the numerator of the rational difference.

All operations defining these rationals commute with reduction at \(p>b\). The sample denominators are at most \(b\); Lagrange interpolation only adds differences between nodes \(1,\dots,q\); and \(D_q'(-jt)\) is a signed power of \(t\) times factorials of integers \(<q\). Here \(t\le b\). Therefore any prime supporting (1) must divide **both** \(A(t,b)\) and \(B(t,b)\). The argument requires neither factoring \(H_b\) nor guessing the residue of \(y\), and the numerical check does not factor either numerator. Higher pole equalities are available but not needed for the following range. In fact the recovered value of \(w_{q-1}\) lies in the prime field, so \(y\) must lie there as well; the new arithmetic test is in exactly the \(f=1\) case not settled by the stronger \(f\ge2\) rank comparison of #167.

## Nonzero exceptional-prime cutoff without a bound on \(t\)

There is also a positive rational certificate for every mixed pair \((t,b)\), without assuming the computed pattern for \(A,B\). Let \(W=w_{q-1}\), and pick an odd-length row: \(i=1,\ h=q+1\) when \(q\) is even, and \(i=t,\ h=q\) when \(q\) is odd. Every supporting prime must divide the numerator of
\[
C(t,b)=\sum_{j=0}^{h-1}\frac{W^{h-1-j}}{i+tj},
\]
since in the field \(W=y^{-1}\). This rational is strictly positive over \(\mathbb R\). At \(W=0\) only its positive constant survives; at \(W\ne0\) multiply the original odd-length row evaluated at \(1/W\) by the positive number \(W^{h-1}\). The original row is positive on the whole real line: it is the integral on \([0,1]\) of \(u^{i-1}\sum_{j<h}(Y u^t)^j\), and a geometric sum of odd length is positive at every real argument. This supplies an unconditional finite pool of possible primes for each mixed pair, even if \(A=B=0\).

For a coarse explicit bound put \(D=b!\), \(T=D^{2q-1}\) and \(M=q b^{2q-1}\). The Lagrange formula at the pole gives \(TW\in\mathbb Z\) and \(|W|\le M\): a summand has at most \(2q-1\) denominator factors of absolute value at most \(b\), and its numerator has at most \(2q-1\) such factors. Thus \(DT^{h-1}C(t,b)\) is a positive integer at most \((q+1)D(MT)^q\). A supporting \(p>b\) divides it, so cannot exceed that bound. This is not a useful small numerical cutoff for large \(t\); computing the actual reduced numerator is sharper. The positivity and height arguments are prose, separate from the Lean algebra and the bounded sweep.

## Results and checks

For every odd \(3\le t\le101\) and \(1\le b\le t^2\), the above rules exclude (1) for **all** \(p>b\). Outside the trivial rows, the replay checks 42,925 exact integer gcds. Finite differences alone fail to exclude 2,498 of these cases; the single geometric equality excludes all 2,498 after removing the support of the primes at most \(b\). This is bounded in \(t,b\), but is not a scan over bounded primes or over degrees \(n\).

A strict-Q3 example with actual rank deficiency is \((p,b,t,d)=(61,22,5,25)\) at \(n=3961507805^2=15693544089075918025\). The band exponent is 10, and the binary scale is \(k=63\). The \(5\times5\) mixed matrix has rank 4 modulo 61; the finite-difference divisor is \(A=36112\), a multiple of 61. The geometric numerator is \(B=-15425922311354\), not divisible by 61; the independent positive odd-row numerator reduces to 24 modulo 61. So the linear relation is genuine, but its kernel contains no allowable geometric progression. Direct division of the original band polynomial by all four \(X^5-y\) with \(y\) of order 5 independently excludes a common root at conductor 25. This example does not assert nonsquareness of the whole discriminant.

The Lean module checks the general cleared-numerator construction, the finite-difference condition, the geometric pole identity, and the strict rank-deficient control's no-geometric-vector calculation and degree/band arithmetic. The all-\(t\le101\) numerator sweep and the rank calculation are separately exact arithmetic.

Python 3.12.16 optimized sweep: 28.058 seconds wall time and 13,056 KiB peak child RSS. The independent direct rational formula agrees with the batched one for every nontrivial row through \(t=15\).

Replay:

    python3 Yamamura/Research/check_truncated_cauchy_band.py --t-max 101 --progress
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean 4.36.0 via Elan: project verifier PASS, 4,210 build jobs, two kernel module replays and eight harness tests. The module has five direct and 3,521 transitive imports.

The missing uniform step is to bound the rough part of the simultaneous arithmetic numerators as \(t\) grows, or recover an actual uncancelled odd valuation by another route. Excluding a potential orbit does not create an active orbit and does not solve the fully split case.

## Lean verification status

`Yamamura.Research.TruncatedCauchyBand` compiles under Lean 4.36 and is kernel-checked: numerator degree control, evaluation at the poles, finite-difference cut, and the geometric pole identity between the two recovered weights in the mixed f=1 sector. Registered as graph node `truncated-cauchy-band-input`. Control of unbounded t, the fully split sector, and the real positivity proof remain unformalized.
