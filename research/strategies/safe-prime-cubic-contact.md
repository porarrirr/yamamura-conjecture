# A cubic Jacobi-sum obstruction at \(p=6q^2+1\)

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870). This is a paper proof in a restricted sector, not a Lean theorem or a uniform residual-degree result.

## Statement

Let \(q=2r+1\ge11\) with \(q,r\) prime, \(n=q^2\) in the strict third dyadic quarter, and \(p=6n+1\) prime. Let \(L=\operatorname{lcm}(1,\dots,n)\), \(A=LF_n\) with its actual constant term, and \(K=\mathbf Q(\zeta_n)\). At a completely split prime, index places by primitive residues \(z\); an inverse pair \(\{z,z^{-1}\}\) is odd when the sum of the two depths of \(A(\zeta_n)\) is odd.

If there is exactly one odd inverse pair at \(p\), then at least one **different** completely split prime \(\ell\equiv1\bmod n\) has an odd inverse pair. In fact, its projected quadratic-character word is nonzero. No assumption on lower-layer contacts is needed.

## Remove the nonsplit words

For an upper prime ideal \(P\), write \(d_P=v_P(A(\zeta_n))\) and \(z_P\) for the residue of \(\zeta_n\). Fix the lower exponent and combine equation (3) of [#805 §1](https://github.com/porarrirr/yamamura-conjecture/blob/1bcf230427f27463f0dd3a8ba6f47e05c28eda00/research/strategies/odd-square-smith-reciprocity.md) at upper exponents \(u,2u\). The resulting formula, also used before folding in [#876](https://github.com/porarrirr/yamamura-conjecture/pull/876), is
\[
\prod_P \chi_P(1+z_P^u)^{d_P}=1
\]
for each \(u\in(\mathbf Z/n)^\times\), with multiplicative quadratic signs. The exceptional primes \(2,q\) do not divide the upper value (monomial reduction). Choose \(b\) of order \(r\) modulo \(n\) and multiply the formulas for \(u,bu\).

For \(f=\operatorname{ord}_n(\ell)\) even, the halfway Frobenius inverts \(t=z_P^u\). Write \(1+t=w(w+w^{-1})\) with \(w^2=t\) in the odd-order root group. The first factor is a square, the second is a nonzero element of the index-two subfield and hence a square in the full residue field. If \(r\mid f\), the multiplier \(b\) is a Frobenius power, and its two factors cancel. Apart from the split case this leaves \(f=q\). Such a prime has \(\ell\equiv1\bmod q\), so \(\ell>q\). If \(\ell<n\), the reduction of \(A\) is a nonzero polynomial in \(X^\ell\) of degree \(\lfloor n/\ell\rfloor<q\) in that variable; it cannot vanish on a primitive root of degree \(q\). If \(\ell>n\), put \(x=z_P^q\). The minimal polynomial is \(Z^q-x\); \(F_n(z_P)=0\) would force \(\sum_{j=0}^{q-1}x^j/(qj+s)=0\) for \(s=1,\dots,q-1\). Clearing denominators in \(s\) gives a polynomial of degree \(\le q-2\) since \(\sum x^j=0\), and its value at zero is \(\prod_{j=1}^{q-1}qj\ne0\). This is impossible. Cf. [#866 §3](https://github.com/porarrirr/yamamura-conjecture/blob/02b3fdbc9a6e4403a651b199ea996d4b084fe82d/research/strategies/fixed-prime-alignment.md).

For split primes \(\chi(1+t^{-1})=\chi(1+t)\), as \(t\) has odd order. Thus if all other split primes have zero projected word, the single pair at \(p\) forces \(\chi_p(1+y)=\chi_p(1+y^b)\) on every primitive \(y\).

## Exclude that invariance

The subgroup \(\langle b,-1\rangle\) has order \(q-1\) and maps bijectively modulo \(q\). The signs would be constant on each of its \(q\) orbits of primitive roots, with signs \(\epsilon_i\). The \(q\)-power map sends each orbit bijectively to \(\mu_q\setminus\{1\}\). At such an \(x\), use \(\prod_{y^q=x}(1+y)=1+x\): its sign is \(\prod_i\epsilon_i\). Therefore, writing \(S=\sum_{y\in\mu_n}\chi_p(1+y)\),
\[
S=1+(q-1)(\sum_i\epsilon_i+\prod_i\epsilon_i)\equiv1\pmod{4(q-1)}.
\]
Here \(\chi_p(2)=1\) since \(p\equiv7\bmod8\), and if \(h\) signs are negative the parenthesis is \(q-2h+(-1)^h\equiv0\bmod4\) because \(q\equiv3\bmod4\).

Inversion gives \(\sum_{y\in\mu_n}\chi_p(1-y)=0\), as \(\chi_p(-1)=-1\). Thus \(S\) is the sum of \(\chi_p(1-x)\) over nonzero cubes, since they are \(\mu_n\cup-\mu_n\). With \(\rho\) an order-three character extended by zero, put \(J=\sum_x\rho(x)\chi_p(1-x)\). The cube indicator gives \(3S+1=J+\overline J\). The Jacobi identity \(J\overline J=p\) follows by setting \(x=ty\) in the double sum: the inner sum over \(y\ne0\) of \(\chi((1-ty)(1-y))\) is \(p-2\) at \(t=1\), and \(-\chi(t)-1\) otherwise for \(t\ne0\), by the fractional-linear change \((1-ty)/(1-y)\). Both \(\rho\) and \(\rho\chi\) are nontrivial.

Hence \(|3S+1|\le2\sqrt p\). If \(S\ne1\), the congruence implies \(|3S+1|\ge12(q-1)-4>2\sqrt p\). So \(J+\overline J=4\). But \(J=a+c\omega\in\mathbf Z[\omega]\), with \(\omega\) primitive cubic, implies \(4p=16+3c^2\). Reducing modulo \(q\) gives \(c^2\equiv-4\bmod q\), impossible.

## Scope and controls

Exact finite-field checks gave \(S=-15\) at \((q,p)=(11,727)\) (outside the strict third quarter) and \(S=-47\) at \((59,20887)\) (inside it), both violating the invariance congruence. In both tests there were no zeros of the actual \(F_n\) among the \(n\)-th roots, so neither is an example of the theorem's contact hypothesis.

The argument forces a second split contribution **if the stated seed exists**. The second prime can have an even number of odd inverse pairs or cancel against the lower conductor. The result neither proves a surviving rational odd valuation nor excludes multiple local-square cancellations satisfying both signs for arbitrary \(q\). Lean formalization not run.
