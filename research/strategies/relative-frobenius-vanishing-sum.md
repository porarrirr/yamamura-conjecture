  File "<stdin>", line 2
    s=open(p).read().replace('This strengthens the full-fibre constant-row screen of
                             ^
SyntaxError: unterminated string literal (detected at line 2)
# A vanishing root sum excludes every full relative Frobenius at prime squares

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7654082943).
This strengthens the full-fibre constant-row screen of
[#712](https://github.com/porarrirr/yamamura-conjecture/pull/712).
For each odd prime \(q\), **no prime with nontrivial
relative Frobenius between the \(q\) and \(q^2\) layers can
divide the upper harmonic norm at degree \(q^2\)**.
The result is unconditional, uniform in \(q\), both
below and above degree, and does not require strict Q3.
In the complete (above-degree) case no rational constant
shift can destroy the obstruction. This removes a whole
cross-conductor sector, not the relatively split overlaps.

## Complete-row obstruction for any cyclotomic divisor

Let \(p>n\) be prime, let \(\alpha\) be a primitive
\(d\)-th root in \(\overline{\mathbb F}_p\), \(d\mid n\),
and let \(R\mid d\) with \(R<d\). Put \(\beta=\alpha^R\),
\(K=\mathbb F_p(\beta)\) and \(m=n/R\).
Assume the relative degree \([\mathbb F_p(\alpha):K]\)
equals \(R\). If \(R\ge m\), then
\[
          \sum_{k=1}^n\frac{\alpha^k}{k}\notin K .
\]
Indeed the \(R\) powers \(1,\alpha,\ldots,\alpha^{R-1}\)
form a basis. The nonconstant row indexed by
\(a=1,\ldots,R-1\) has coefficient
\[
                L(a)=\sum_{j=0}^{m-1}
                              \frac{\beta^j}{a+Rj}.
\]
The constant row contains the omitted multiples of \(R\),
but need not be examined. The common denominator of
\(L(Z)\) is \(\prod_j(Z+Rj)\). Its numerator \(N(Z)\)
ordinarily has degree at most \(m-1\); the coefficient
of \(Z^{m-1}\) is \(\sum_{j=0}^{m-1}\beta^j=0\),
since \(\beta^m=1\) and \(\beta\ne1\).
Thus \(N\) has degree at most \(m-2\).
The poles are distinct since \(p>n\), and \(N\ne0\)
by evaluation at any pole \(-Rj\), where the sole
surviving summand is its nonzero residue \(\beta^j\)
times a nonzero product. The potential zeros
\(a=1,\ldots,R-1\) are distinct, and none is a pole
because \(1\le a+Rj\le n<p\). There are at least
\(m-1\) of them, a contradiction.
The zero-sum degree drop and root count are Lean-checked.
The claim persists for any constant added in \(K\),
and not just for the constant \(1\).

## Below-degree obstruction and the prime square

For \(p\le n\), \(p\nmid n\), normalize by the highest
\(p\)-power \(P\le n\) and let \(b=\lfloor n/P\rfloor\).
Modulo \(p\) the harmonic polynomial is a nonzero
scalar times \(X^P\sum_{j=1}^b (X^P)^{j-1}/j\).
Here \(b<p\) and \(bp\le n\), so \(b^2<n\).
A nonzero stationary contact therefore has full
residue degree at most \(b-1<\sqrt n\); raising to
\(P\) is Frobenius and preserves that degree.
This excludes the relative degree \(R\ge\sqrt n\)
below degree, since full degree is at least \(R\).
This below-degree argument is for the actual integral
normalization (not a constant added after normalization).

At \(n=q^2\), the upper-layer degree over the lower
residue field is either \(1\) or \(q\), because the
kernel of reduction \((\mathbb Z/q^2)^\times\to
(\mathbb Z/q)^\times\) has order \(q\).
In the latter case apply the complete argument with
\(R=m=q\), or the band bound, according as \(p>n\)
or \(p\le n\). At the ramified prime \(q\), the
actual normalized polynomial reduces to its leading
monomial and is a unit at cyclotomic roots.
Thus every rational prime of the upper norm satisfies
\[
                         p^{q-1}\equiv1\bmod q^2 .
\]
In particular upper and lower valuations **cannot**
cancel at any prime which fails this congruence.
If an independent odd lower valuation is found outside
these \(q-1\) classes, it is already a rational witness.
Likewise, for \(n=q^{2e}\) the relative lift index
\(q^s\) of a conductor \(q^j\) must have \(s<e\) at
every tame prime; the argument is not confined to
the top conductor.

Two simple bounds follow. For an odd \(p\le q^2\)
in the upper norm, order \(1\) or \(2\) modulo \(q^2\)
is impossible (the only nonzero representatives
would be \(1\) and the even integer \(q^2-1\)).
Consequently \(b\ge4\), hence \(p\le q^2/4\).
For a safe prime \(q=2\ell+1\ge11\), \(\ell\) prime,
the only orders left are \(\ell,2\ell\).
There cannot be \(p<q\): then \(p^2\le q^2\), and
\(p\ge b+1\ge\ell+2\) forces
\(b\le q^2/(\ell+2)^2<\ell+1\), a contradiction.
For \(p>q\), order \(2\ell\) forces \(b\ge q\) and
\(p\le q\), again impossible. Thus the entire
below-degree upper support for safe \(q\) lies among
\[
       q<p\le \left\lfloor q^2/(\ell+1)\right\rfloor
                =2q-2,\qquad p^\ell\equiv1\bmod q^2 .
\]
This conclusion is a restriction, not a universal
claim that those candidates have no contact.

Run `python3 Yamamura/Research/check_relative_frobenius_vanishing_sum.py`
with python-flint for numerator controls, relative fibres,
direct large and small valuations modulo tame primes, and
safe-prime candidate controls. Lean formalizes the weighted
root bound; Frobenius, decimation and arithmetic deductions
are written above. A relatively split upper factor may
still cancel a lower factor. No result on arbitrary-degree
discriminant nonsquareness follows without that further step.

## A safe-prime contact below degree is isolated

There is a useful strengthening of the safe-prime
restriction. At any upper-supported tame prime \(p\le
q^2\), the lower and upper nontrivial cyclotomic
roots have the **same** residue degree
\(f=\operatorname{ord}_q(p)\), by the all-prime
relative-split theorem. The *sum* of the sizes of
all their contact orbits is at most \(b-1\), not
a separate bound for each conductor, because both
packets use the same normalized harmonic polynomial.
Thus whenever \(2f>b-1\) there is exactly one orbit
and no cross or internal collision.

For the safe-prime candidates above, \(f=\ell\) and
\(b-1\le q-2=2\ell-1\), so this bound always applies.
The odd integer \(\ell\) is the residue degree.
If the one contact has odd depth, its odd valuation
survives in the **full** rational discriminant.
If the depth is even, or no candidate has positive
valuation, this proves no witness. The check
at safe \(q<2000\) only gives the three numerical
candidates \((q,p)=(47,53),(47,71),(1319,1567)\),
and none has an upper contact; the isolation result
itself is independent of any bound on \(q\).
