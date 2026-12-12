# Neutrality of the wild identity fibre through the denominator gap

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7639774475)), #569, #693, #695, #697. Exploration, actual constant one.

Let \(n>1\) be an odd square, \(p\mid n\) an odd prime,
\(a=p^{v_p(n)}, m=n/a\). Put \(A=L F_n\), \(e=p^h\) the largest power
of \(p\) at most \(n\), \(b=\lfloor n/e\rfloor\), and
\(H_b(X)=\sum_{i=1}^b X^i/i\).
The trace forms for \(U,V\) in #693 have weights \(A(z)\) and
\((1-z)A(z)\) on the nonidentity \(n\)-th roots.

**Uniform local reduction.** Put \(s=v_p(n)\) and \(d=v_p(A(1))\).
If \(1\le d\le h-s+1\), the wild identity fibre (the nontrivial \(a\)-th roots)
contributes square determinant and Hasse sign \(+1\) to **both** forms.
This statement still holds if other fibres are non-unimodular; the
identity fibre can be removed without changing either local invariant.
If moreover \(\gcd(X^m-1,H_b)=X-1\) over \(\mathbb F_p\), then the
full local Hasse pair is \((+1,+1)\). Such a ramified collision cannot
supply the negative sign required on the entire collision set.

## The identity fibre

Reduce \(A\) modulo \(X^a-1\) and \(p^d\). Each surviving nonconstant
term \(L X^j/j\) has \(h-v_p(j)<d\), hence
\(v_p(j)\ge h-d+1\ge s\). It becomes constant in the cyclic quotient,
and the entire constant is \(A(1)\equiv0mod p^d\).
Thus the integral cyclic representative is \(p^d B\).
Its evaluation \(B(1)\) is a unit by the definition of \(d\).
In each field of the identity fibre the coordinate \(z\) reduces to
1. Thus \(B(z)/B(1)\) has residue 1 and is a square by Hensel's lemma
in odd residual characteristic. Put \(c=p^d B(1)\). The two trace forms
on this fibre are \(cT_1\) and \(cT_{1-z}\) in the critical algebra of
\(S_a=(X^a-1)/(X-1)\).

The unweighted trace form on the full cyclic algebra, divided by
the square \(a\), has the inversion permutation as Gram matrix in
the power basis. It is \(\langle 1\rangle\) plus \((a-1)/2\)
hyperbolic planes. The separated root 1 has square coefficient,
so \(T_1\) on the critical algebra is hyperbolic, with square
determinant and Hasse \(+1\) at odd \(p\). The Gram matrix for
\(T_{1-z}/a\) in the critical power basis is integral (use cyclic
coefficient pairing: the identity summand vanishes) and determinant
\(\operatorname{disc}(S_a)N(1-z)/a^{a-1}
=a^{a-2}a/a^{a-1}=1\). Hence its odd-place Hasse sign is \(+1\):
a unimodular form over an odd local ring diagonalizes with unit
entries, and Hilbert symbols of pairs of units are trivial.

Both dimensions are \(a-1\equiv0\bmod8\). Scaling a diagonal
\(d\)-form by \(c\) multiplies its Hasse sign by
\((c,c)_p^{\binom d2}(c,\det)_p^{d-1}\) and its determinant by
\(c^d\), so both invariants are unchanged here. Orthogonal sum with
a square-determinant form of Hasse \(+1\) leaves both invariants of
the companion unchanged, without any assumption on the companion.

## The other fibres and a two-digit depth-one entry test

The tame \(m\)-th roots are obtained in an étale unramified integer
algebra. For each Frobenius orbit with representative \(y\ne1\),
take the full wild cyclic fibre \(z=y t\), \(t^a=1\).
When \(H_b(y)\ne0\) its weight \(A(yt)\) is a unit in the integral
cyclic algebra: its reduction is a unit in the primary algebra
because its constant value at \(t=1\) is nonzero. The same is true
of \((1-yt)A(yt)\). The coefficient pairing on the cyclic group
algebra is unimodular, hence remains so when composed with these
unit multiplications. Transfer through the unramified tame trace,
a perfect integral pairing, preserves unimodularity. The normalized
trace pairing equals this coefficient pairing, with scalar \(a\),
a rational square. Consequently the entire complement of the
identity fibre is unimodular under the gcd hypothesis, and has both
Hasse signs \(+1\). Its unit determinant need not be assumed square.

When \(h\ge2\), the valuation-one hypothesis has a direct two-digit
test. Write \(r=\lfloor n/p^{h-1}\rfloor\bmod p\) and \(\lambda=L/e\).
Only denominator levels \(h,h-1\) survive modulo \(p^2\).
At level \(h-1\) complete blocks of nonzero residues have reciprocal
sum zero modulo \(p\), leaving \(H_r(1)\). Under \(H_b(1)=0\bmod p\):
\[
    A(1)/p\equiv\lambda\bigl(H_b(1)/p+H_r(1)\bigr)\pmod p .
\]
At \(p=3,b=2\) the depth-one condition is \(r\ne1\);
at \(p=5,b=4\) it is \(r=1,2,3\). The criterion concerns
this identity fibre, not other ramified or tame collision primes.

## Actual strict-Q3 controls and a nonempty-set exclusion

At \(115^2=13225,p=5\) and \(117^2=13689,p=3\) the gcd hypothesis
holds, depth is one, and the full local Hasse pair is \((+1,+1)\).
Their wild identity dimensions are 24 and 80 respectively.
The strict-Q3 degree \(225^2=50625\) at \(p=3\) has **depth two**,
with bound \(h-s+1=6\); the same neutrality applies. The exact
identity determinants have valuations 164 and 160 for \(U,V\),
respectively, and both normalized units are 1 mod 3.
Exact modular Hankel diagonalization on those fibre dimensions
independently gives the same pair. In particular the positive
ramified corank at 3 in #697 contributes no negative sign.

At the same actual degree \(117^2\), there is a different collision
at 11 and the **full** discriminant is not square in \(\mathbb Q_{11}\).
The only colliding critical factor modulo 11 is \(X^2+X+1\);
it is the actual conductor-3 factor. The normalized local value
of \(A/p\) in that factor is \(4+3z\), of norm \(2\bmod11\).
The remaining resultant is a unit with residue 1, computed by
dividing \(S_n\) by the conductor-3 factor and evaluating the
band-10 resultant. So the valuation is 2 but the normalized unit
is 2, a nonresidue mod 11. This directly excludes the simultaneous
conditions at one strict-Q3 degree with nonempty collision set
regardless of any unenumerated larger collisions. It is not a
claim of new coverage of the endpoint.

Replay with Python 3.12.16/python-flint 0.9:
\`python3 Yamamura/Research/check_ramified_identity_sign.py\`.
Lean checks the dimension and scalar-pair parity arithmetic,
not the local field decomposition. Open: eliminate simultaneous
matching signs at arbitrary remaining tame collision primes
and at ramified blocks beyond the denominator-gap bound.
