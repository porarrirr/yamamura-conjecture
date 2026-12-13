# Uniform visibility for relative norm-one signs

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870), [#861](https://github.com/porarrirr/yamamura-conjecture/pull/861), and [#863](https://github.com/porarrirr/yamamura-conjecture/pull/863). This refines the short-size visibility test and the aggregate cyclic-word criterion. It does not guarantee an actual seed, a surviving rational odd valuation, or an all-site contradiction.

Let \(q\ge5\) be prime, \(n=q^2\) in strict Q3, and \(p\nmid2q\) with \(f=\operatorname{ord}_{n}(p)\) odd and \(q\nmid f\). Write \(Q=p^f,\ k=(Q-1)/n,\ N=q(q-1)/(2f)\). Let \(z\in\mathbf F_Q\) be a primitive \(n\)-th root. The real upper places above \(p\) form a torsor of the cyclic group of order \(N\), obtained from \((\mathbf Z/n)^\times\) by quotienting by inversion and the Frobenius subgroup. Choose a generator and let \(T\) denote the shift. A relative norm-one twist is the centered circular unit \((1-\zeta^{a})/(1-\zeta)\) with the centering root-of-unity factor and \(a\) generating \(1+q\mathbf Z/q^2\mathbf Z\). The centering does not affect its quadratic sign in the odd-order residue-root group. Write \(D\) for its unweighted binary character word.

Conceptually, the entries of \(D\) are differences of the sign of \(1-y\) under a relative shift. The difference is well-defined modulo inversion and Frobenius: inversion adds the same constant bit to both signs, and Frobenius preserves the quadratic character. Moreover
\[
\Psi(T)D=0,\qquad \Psi(T)=1+T^{N/q}+\cdots+T^{(q-1)N/q},
\]
by the norm-one law, since each orbit of the relative subgroup has \(q\) places.

## Uniform nonzero-word criterion

We show \(D\ne0\) whenever \(Q\le(n-q-1)^2/4\). Otherwise \(D=0\) makes \(y\mapsto\chi(1-y)\) constant on each primitive coset of \(\mu_q\) in \(\mu_n\). For each \(\omega\in\mu_q\setminus\{1\}\), write
\[
S_\omega=\sum_{y\in\mu_n}\chi((1-y)(1-\omega y)).
\]
The primitive cosets contribute exactly \(n-q\). Put \(g(y)=\chi(1-y)\) on \(\mu_q\). The sum of the lower-coset terms over all \(\omega\ne1\) is \((\sum g)^2-\sum g^2\ge-(q-1)\). Hence choose \(\omega\ne1\) for which \(S_\omega\ge n-q-1\).

The polynomial \(P(t)=(1-t^k)(1-\omega t^k)\) has \(2k\) distinct roots, all in \(\mathbf F_Q\), and square leading coefficient \(\omega\). Also \(\sum_t\chi(P(t))=1+kS_\omega\). For a root \(a\), the change of variables \(t=a+1/X\) gives a squarefree polynomial \(X^{2k}P(a+1/X)\) of degree \(2k-1\); its constant term is the square leading coefficient of \(P\). Its character sum is \(2+kS_\omega\). The [multiplicative Weil bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14) implies
\[
k(n-q-1)+2\le (2k-2)\sqrt Q.
\]
This is impossible in the claimed range.

## Apply to aggregate upper parity

Write \(b(T)\) for the actual parity profile in the real upper field (the valuation of \(F_n(\zeta)F_n(\zeta^{-1})\) there). Reversing coordinates if necessary, the word of aggregate signs at \(p\) is the cyclic correlation \(b(T)D\). If \(\gcd(b,\Psi)=1\) over \(\mathbf F_2\), then \(b(T)D=0\) would force \(D=0\) by Bézout. Reversing either convention replaces a polynomial by a reciprocal and preserves the gcd test. This argument also handles repeated factors of \(T^N-1\).

Thus in the stated \(Q\)-range, \(\gcd(b,\Psi)=1\) ensures a nonzero local word. The product of the conjugate relative Hilbert-symbol identities in [#861–#863](https://github.com/porarrirr/yamamura-conjecture/pull/863) then forces a different rational prime with a nonzero relative-sign word, hence a nonconstant parity fibre. The dyadic, conductor, and even Frobenius sectors are handled in that prior argument. No conclusion about the parity of the rational norm at the companion follows.

Some gcd tests not requiring an actual word computation:

* One position always works. Two positions with cyclic index difference \(t\) work if \(q\nmid t\): every root of \(\Psi\) has order divisible by \(q\). Equivalently their direction has a nontrivial relative-order component, so the two positions need not lie in one parent.
* For a profile supported in one fibre, there is a monomial times \(b_0(T^{N/q})\); the criterion reduces to \(\gcd(b_0,\Phi_q)=1\). If \(\operatorname{ord}_q(2)=q-1\), every nonconstant \(q\)-bit profile works.
* If \(\operatorname{ord}_q(2)\) is even, any one to four positions in one fibre work, as do their complements in that fibre. At a primitive \(q\)-th root over \(\overline{\mathbf F}_2\), the halfway Frobenius inverts the group. A relation \(a+b=c\) gives \(a^{-1}+b^{-1}=c^{-1}\) and then \(a^3=c^3\), impossible for distinct \(q\)-th roots, \(q\ge5\). A relation \(a+b=c+d\) between disjoint pairs gives equal nonzero sums and, after Frobenius, equal inverse sums; hence \(ab=cd\) and the unordered pairs must coincide. The one- and two-term cases are immediate. The complement adds \(\Phi_q\). The inversion and triple identities are verified in Lean in the accompanying module; the Weil estimate and the arithmetic bridge are paper arguments.

The general remaining obstruction is a parity profile in the cyclic kernel, primes outside the size bound, or cancellation of several nonzero words at distinct rational primes.
