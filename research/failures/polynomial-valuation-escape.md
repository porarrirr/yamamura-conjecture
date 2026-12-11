# Polynomial-scale escape from selectors using odd valuations

Refs #1 (scope 7586483265), #202, #573 and #574. The fixed target,
result, graph, toolchain, workflow and verifier are unchanged.

## Claim

Set \(X=2^k\), \(I_X=[3X/2,7X/4)\), and
\(\delta=\sqrt{7/4}-\sqrt{3/2}>1/12\).
For all sufficiently large \(k\), at least three quarters of the
prime squares \(n=q^2\) in \(I_X\) have even discriminant valuation
at **every** prime \(p\le X^{1/6}/2\).
For \(2\le B=o(X^{1/6})\) the fraction of exceptional prime squares is
\(O(B^3/\sqrt X)=o(1)\). This strengthens the logarithmic
odd-valuation-only cutoff in #574, not its separate result about
actual local squares.

For any fixed odd square \(A\), take degrees \(n=Aq^2\) with \(q\) prime
and \(q\nmid A\). At least three quarters of these degrees in each
sufficiently large \(I_X\) have every **normalized \(q\)-containing
cyclotomic factor** a unit simultaneously at every
\(p\le (X/A)^{1/6}/2\), including \(p\mid A\). The \(q\)-free
factors may still be nonunits.

## Exact collision certificate

At \(p\le n\), set \(p^e\le n<p^{e+1}\) and
\(b=\lfloor n/p^e\rfloor\), so \(1\le b\le p-1\). Modulo \(p\),
the polynomial \(p^e F_n(X)\) is \(H_b(X^{p^e})=H_b(X)^{p^e}\),
where \(H_b(Y)=\sum_{i=1}^b Y^i/i\). Since cyclotomic roots are
nonzero, only \(H_b(X)/X\), of degree \(b-1\le p-2\), can cause a
collision.

For prime square \(n=q^2\) at \(p\ne q\) the two conductors are
\(q,q^2\). If either normalized resultant vanishes modulo \(p\),
some irreducible factor of \(H_b/X\) of positive degree \(d\le p-2\)
contains a primitive \(q^j\)-th root in \(\mathbf F_{p^d}\)
(\(j=1\) or 2), hence \(q^j\mid p^d-1\). The converse need not hold.

For \(Aq^2\) the \(q\)-containing conductors are \(m=a q^j\), \(a\mid A\).
Since \(p\ne q\), deleting the \(p\)-part from \(m=p^t u\) leaves
\(q^j\mid u\). For \(t>0\), the reduction of \(\Phi_m\) is
\(\Phi_u^{\varphi(p^t)}\): reduce
\(\Phi_m(X)\Phi_u(X^{p^{t-1}})=\Phi_u(X^{p^t})\), apply Frobenius,
and cancel the nonzero monic polynomial. Any shared root is
primitive of order \(u\), so again \(q^j\mid p^d-1\). The resulting
multiplicity does not affect the unit criterion. At \(p=2\), the
leading band is 1, so \(H_b/X=1\) and no collision is possible.

For odd square \(n\), the derivative resultant gives
\[
\operatorname{disc}(F_n)=n p^{-e(n-1)}
 \operatorname{Res}(1+X+\cdots+X^{n-1},p^eF_n).
\]
The multiplier is a rational square. For \(q^2\) the geometric
polynomial has just the two displayed conductors, so if both
normalized factors are units the actual valuation is the even
integer \(-e(n-1)\). At \(p=q\), which lies above the claimed
cutoff, Band 1 also gives a unit of residue 1. Unit at other
odd primes neither requires residue 1 nor implies square.

## Count prime roots excluded by the certificate

Consider the positive integer
\[
 U(B)=\prod_{\substack{p\le B\\p\ \mathrm{prime}}}
      \prod_{d=1}^{p-2}(p^d-1).
\]
Any exception must have its degree prime \(q\) divide \(U(B)\).
This single product contains every relevant band and prime without
depending on the chosen \(q\). Exact finite support can also be
tested by modular powers without constructing the product. An
upper-conductor collision even requires \(q^2\mid U(B)\), so for
upper collisions alone the budget charges \(2\log q\) per prime.

The total logarithmic mass of distinct exceptional prime roots is
at most \(\log U(B)\), and
\[
 \log U(B)\le \tfrac12\sum_{p\le B}p^2\log p
              = (1+o(1)) B^3/6
\]
by the prime number theorem (\(\vartheta(t)\sim t\)) and partial
summation. In particular \(\log U(B)=O(B^3)\) for all \(B\ge2\).
For a fixed pattern \(A\), the allowed \(q\) interval has logarithmic
prime mass \((\delta+o(1))\sqrt{X/A}\), by the same prime number
theorem. All those primes have \(\log q=\tfrac12\log(X/A)+O(1)\),
so the proportion bound transfers to unweighted counts.
With \(B=(X/A)^{1/6}/2\), the excluded proportion is at most
\(1/(48\delta)+o(1)<1/4\); with \(B=o((X/A)^{1/6})\) it is
\(O(B^3/\sqrt{X/A})\).

This rules out universal odd-valuation selectors restricted to
this polynomial cutoff. It does not rule out angular nonsquare
units at small primes, and does not prove any rational discriminant
to be square. The positive task is to use angular information or
prove a surviving valuation beyond the cutoff.

## Reproduction and scope

    python3 Yamamura/Research/check_polynomial_valuation_escape.py
    lake env lean Yamamura/Research/PolynomialValuationEscape.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The replay covers 1,580 band gcds and 470 independent full
normalized reductions. Six actual collisions are lower-conductor
and none is upper in this range; an independent positive upper
control uses the constructed linear polynomial with primitive
ninth root 4 over \(\mathbf F_{19}\). There are also 33 exact
product controls, 17 with sampled prime roots. The asymptotic
argument does not depend on the finite sample.

Lean checks the irreducible-divisor degree argument, zero-resultant
criterion and finite distinct-prime budget. The reduction from
the actual discriminant and the analytic count are paper proofs,
not linked Lean endpoints.

## Lean verification status

`Yamamura.Research.PolynomialValuationEscape` compiles under Lean 4.36 and is kernel-checked: the cyclotomic irreducible degree constraint `q^j ∣ p^d − 1` at a collision, zero-resultant extraction, and the finite support budget. Registered as graph node `polynomial-valuation-escape-input`. Discriminant assembly and the analytic counting argument remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.PolynomialValuationEscape` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (5,716 build jobs; kernel replays of `Yamamura.Research.PolynomialValuationEscape` and `Yamamura.Target`; import/axiom audit clean).
