# Nested squarefree-kernel cuts in pure even prime powers

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7654393068).
Extend the lower-kernel Teichmüller test of
[#305](https://github.com/porarrirr/yamamura-conjecture/pull/305)
to a whole family of conductor cuts at \(n=q^{2e}\).
This isolates actual odd valuations at primes that already
lift beyond \(q^2\). It is not a proof that a failing cut
exists at every prescribed degree.

Let \(q\) be odd prime, \(h\) the odd part of \(q-1\),
\(W_j=\operatorname{Res}(\Phi_{q^j},A)\), \(1\le j\le2e\),
and \(A=L_nF_n\). Each \(W_j\) is positive (the roots
pair by complex conjugation) and is a \(q\)-unit:
the normalized polynomial at \(q\) reduces to its
leading monomial \(X^n\) up to a unit.
Let \(L_J=\prod_{j\le J}W_j\), \(U_J=\prod_{j>J}W_j\).
For any positive integer \(T\), let \(K(T)\) be its
positive canonical squarefree kernel.

For every \(e\le J<2e\), the following is necessary
for a square discriminant at \(n\):
\[
             K(L_J)^h\equiv1\pmod{q^{\,J-e+2}}.        \tag{1}
\]
In fact **every** rational prime of \(K(L_J)\) must
satisfy the same congruence. The aggregate test (1)
is weaker, because residue factors can cancel.
The equality of odd prime supports for a square product,
and the resulting modular product implication, are proved
in Lean, without a factorization or valuation oracle.
The case \(e=1,J=1\) is precisely the restriction in #305.

## Why all later packets obey the required classes

At tame \(p\ne q\) write
\[
 f_j=\operatorname{ord}_{q^j}(p)=Bq^{s_j},\qquad
 B=\operatorname{ord}_q(p)\mid(q-1).
\]
Every valuation \(v_p(W_j)\) is a multiple of \(f_j\).
If it is odd then \(B\) is odd, \(B\mid h\) and
\(t=v_q(p^h-1)=v_q(p^B-1)\ge1\); the usual lifted
order formula gives \(s_j=\max(0,j-t)\).
Any contact has \(q^{s_j}<q^e\): below degree the
leading band has degree \(<q^e\); above degree use
the full-fibre Cauchy numerator bound of [#811](https://github.com/porarrirr/yamamura-conjecture/pull/811)
with relative degree \(R=q^{s_j}\), or the earlier,
stronger support bound in [#253](https://github.com/porarrirr/yamamura-conjecture/pull/253).
Thus \(j\le t+e-1\) for any odd valuation in a packet.
In particular any odd valuation of \(U_J\) must have
\(t\ge J-e+2\). Since the full product \(L_J U_J\)
has the squareclass of the discriminant, a square
forces \(K(L_J)=K(U_J)\). This proves (1).

One can also use the restriction locally without computing
either integer norm. Given \(p\) of odd base order \(B\),
\(t=v_q(p^B-1)\), exact odd valuation of the prefix
\(L_{\min(2e,t+e-1)}\) already guarantees nonsquareness.
At below-degree primes the cutoff improves further to
\[
 j\le t+\left\lfloor
            \log_q\big((b-1)/B\big)\right\rfloor
 \quad\text{when }j>t,
\]
where \(b=\lfloor n/p^\nu\rfloor\). This follows because
the normalized leading polynomial has only \(b-1\)
slots for a nonzero contact orbit, whose size is
\(B q^{j-t}\). The q-ramified prime contributes no
exception. In particular no assumption about the
old two Hasse signs is needed for a witness of this type.

## Actual Q3 controls and propagation

The Python checker obtains exact local prefix certificates
at the following examples. All have \(t\ge2\), so their
primes would **pass** the old modulo-\(q^2\) congruence,
but fail the deeper class required in (1). Each prefix
has one linear contact and exact depth one. The listed
residue is the normalized divided value.
\[
\begin{array}{rrrrrrrr}
q&2e&p&t&J&b&r&\text{unit}\\\hline
3&20&379&3&12&64&271&71\\
3&32&19&2&17&15&11&12\\
3&44&163&4&25&12&41&136\\
5&18&151&2&10&48&148&83\\
5&24&101&2&13&5&87&39\\
7&12&197&2&7&9&40&172\\
11&10&1453&2&6&8&1367&1366
\end{array}
\]
Here “fail” at the chosen prime means \(p\) is an
odd divisor of \(K(L_J)\) outside the allowed class;
we do not claim that the aggregate product (1) fails
in every example. The new certificates prove non-square
by the support version, not by factoring the prefix
or evaluating the full resultant.

Each fixed \((q,p)\) control propagates to unbounded
strict-Q3 even exponents: keep the leading two
base-\(p\) digits and the strict dyadic quarter by
simultaneous recurrent returns of \(E\log_pq\)
and \(E\log_2q\) modulo 1 on the even progression.
No logarithmic independence is assumed. The set of
geometric \(q\)-power contacts is stable once \(E\)
exceeds every possible \(q\)-power order exponent of
the normalized leading polynomial; the script
checks this already at the listed exponents, since
\(q^{E+1}\nmid p^d-1\) for \(1\le d\le b\).
For the sole split contact (order dividing \(p-1\)),
the first two digits determine the normalized value
modulo \(p^2\): terms of nonzero precision have
indices divisible by \(p^{\nu-1}\), whose action
on its Teichmüller lift is the identity.
Thus its depth stays one, while \(t\) is fixed
and the prefix cutoff \(J=e+t-1\) grows.
These are prescribed infinite families, not arbitrary
prime-power or prime-square coverage.

Replay with `python3 Yamamura/Research/check_prime_power_squarefree_kernel_filtration.py`.
The support compression will settle arbitrary hard
degrees only if one can force a bad prefix prime or
prove its aggregate parameter is nontrivial for some
cut; compensating odd valuations that satisfy all the
remaining classes are not excluded here.
