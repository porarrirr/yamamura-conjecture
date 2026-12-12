# Limits of the reciprocal-fibre degree cut

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#625](https://github.com/porarrirr/yamamura-conjecture/pull/625) and
[reciprocal compression](../strategies/reciprocal-fibre-saturation.md).

**Overstrong support selector.** Being free of reciprocal complete
primitive fibres at a prime does not make the full angular class
nonsquare. For strict-Q3 \(N=1859^2\), \(p=3469321\), the new degree
cut excludes paired primitive fibres, but the full discriminant
normalized unit \(378427\) is square at \(p\). The separate witness at
23 certifies non-squareness over \(\mathbf Q\), not at \(p\). In the
below-degree leading band 27 the pair \(N=117^2,\ p=503\) is an
independent angular-square control (unit 229) although the
root-type exclusion applies. Replay the former with
`python3 Yamamura/Research/check_reciprocal_fibre_saturation.py --large-full-resultant`;
the latter uses the same script without the option.

**Prime-power conductors at maximal compression.** Assume \(N\) is an
odd square, \(d=\ell^\alpha\mid N\), \(p\nmid d\), and
\(\operatorname{ord}_d(p)=h\,\ell^e\), \(h\mid\ell-1\), \(e\ge1\).
Maximal relative compression is \(t=\ell^e\): via lifting multiplicative
orders, reducing the conductor by \(t\) leaves order \(h\), and further
reductions cannot remove another power from the residue degree. At
this base, an orbit with its inverse has \(c=h\) distinct roots when
\(h\) is even, and \(c=2h\) when \(h\) is odd, using cyclicity modulo
\(\ell^{\alpha-e}\). In either case \(c\) is even and divides \(\ell-1\).
Only the case of one orbit and its inverse is asserted.

Write \(N=\ell^{2A}u^2\), \(\ell\nmid u\), and \(v=2A-e\ge1\).
The old simultaneous bound can pass while the new one fails only if
\[
       c\le \ell^v u^2-c\ell^e\le 2c-2 .
\]
The difference is divisible by \(\ell^{\min(v,e)}\) and \(2c-2<2\ell\).
It would have to equal \(\ell\), with \(\min(v,e)=1\) and
\(c=\ell-1\) (any proper divisor is at most \((\ell-1)/2\)).
If \(e=1\), division by \(\ell\) forces
\(\ell^{v-1}u^2=\ell\), impossible since \(v-1\) is even.
Otherwise \(v=1\), \(e=2j+1\), \(j\ge1\), and
\(u^2=1+(\ell-1)\ell^{2j}\). This forces
\(u\equiv\pm1\bmod\ell^{2j}\) by odd prime-power factorization of
\(u^2-1\); yet \(1<u<\ell^{2j}-1\), by squaring the endpoints.
Contradiction. Thus for this case taking a smaller \(t\) can create
an apparent improvement already obtained from the old bound at the
largest \(t\). The composite-conductor control avoids that redundancy.
The arithmetic above does not rule out \(t=1\), additional independent
orbits, or the extra degree savings in the constant-free below band.

**Complete-log boundary.** At \(b=p-1=tq\) and constant \(c=0\), the
two positive exponents \(j,q+1-j\) have reversed falling factorials
related by
\[
       (t(q+1-j))_t=(-1)^t(tj)_t \pmod p.
\]
Consequently \(Y^{q+1}I(Y^{-1})=(-1)^t I(Y)\): the reciprocal
cancellation polynomial is identically zero, in agreement with
the vanishing \(b+1\) factor in its next-jet formula. Do not extend
the support bounds to this boundary by ignoring that hypothesis.
This is a failure of the auxiliary selector only.
