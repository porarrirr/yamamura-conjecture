# An exact finite-log filter for completely split prime-square contacts

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7654213095).
After the relative Frobenius restriction (see
[#305](https://github.com/porarrirr/yamamura-conjecture/pull/305)
and the formal Cauchy lemma in
[#811](https://github.com/porarrirr/yamamura-conjecture/pull/811)),
one remaining overlap sector is \(p\equiv1\bmod q^2\).
Here one can test each stationary root at \(p=cq^2+1\)
with only \(c\) modular powers, and obtain a complete
angular certificate once the finite list of contacts
is identified. The formula is an exact generalization
of the roots-of-unity filter at two-term half bands
(compare [#598](https://github.com/porarrirr/yamamura-conjecture/pull/598)).
It is not a proof that mixed overlaps never occur.

## Exact root test

For general \(n\mid p-1\), put \(c=(p-1)/n\).
Given \(r\in\mathbb F_p^\times\) with \(r^n=1\), choose
\(s\in\mathbb F_p^\times\) with \(s^c=r\); this exists
since the image of the \(c\)-th power map is the full
\(n\)-th roots subgroup. Let \(\omega\) have order \(c\).
Over \(\mathbb F_p\) the finite logarithm
\[
                   \Lambda(z)=\sum_{k=1}^{p-1}\frac{z^k}{k}
\]
satisfies
\[
 F_n(r)=1+\sum_{i=0}^{c-1}\Lambda(\omega^i s).
 \tag{1}
\]
Indeed the root sum kills exactly the exponents not
divisible by \(c\), and the surviving coefficient at
\(k=cj\) becomes \(c/(cj)=1/j\). The root filter is
Lean-checked. The usual binomial coefficient identity
gives \(\Lambda(z)=(1-\tilde z^p-(1-\tilde z)^p)/p\bmod p\)
for any integral lift \(\tilde z\). Choose Teichmüller
lifts \(w,s\) modulo \(p^2\), so \(w^c=1\) and
\(\sum w^i=0\) exactly modulo \(p^2\) when \(c>1\).
It follows that a contact is equivalent to the explicit
test
\[
          \sum_{i=0}^{c-1}(1-w^i s)^p
                              \equiv c+p\bmod p^2.
 \tag{2}
\]
This uses \(O(c\log p)\) modular operations and avoids
an \(n\)-term rational sum per root. To scan the lower
packet at \(q^2\), take \(s=g^{qj}\) from a **full**
generator \(g\) lifted to \(p^2\): restricting \(s\)
to the \(q^2\)-roots loses roots when \(q\mid c\).
For example \(q=5,p=751,c=30\) does have the lower
contact 80, refuting any claim of no lower support
at the completely split lifts.

Scan all nonidentity \(q^2\)-roots with (2), separating
orders \(q\) and \(q^2\). On noncontacts, the same value
formula modulo \(p\) gives the regular product
\(R=\prod F_n(r)\) over the regular roots. For the
few contacts, evaluate the original sum modulo \(p^2\)
at their Teichmüller lifts to certify depth one and
the angular unit. The normalization of \(L_n\) is a
unit at \(p>n\) and contributes a rational square
to the full product, since \(n-1\) is even.
No derivative approximation or guessed depth is required.

## Exact actual controls

The standalone checker reproduces this data:
\[
\begin{array}{r|r|r|r|r|r}
q&p&c&\text{sole upper root}&R&F_n(\tilde r)/p\bmod p\\\hline
79&137303&22&66228&49060&122963\\
167&278891&10&157808&20394&45711\\
229&524411&10&150216&32070&464878 .
\end{array}
\]
The first two are controls from [#663](https://github.com/porarrirr/yamamura-conjecture/pull/663).
For \(q=229\), the degree \(52441\) is strict Q3, the
full contact count is exactly one, and the normalized
valuation at \(524411\) is exactly one, independently
proving nonsquareness. This is a specific above-degree
witness at an already-covered degree.
The chosen lower example \(q=5,p=751\) has no upper root
and depth one at its lower root.

For an exact **bounded** search of mixed contacts,
compile the companion C++ scanner and run:
`/tmp/split-fibre 3 2000 100` (74 strict-Q3 roots,
455 prime pairs, one lower contact prime and no mixed)
and `/tmp/split-fibre 2001 12000 16` (250 roots,
138 prime pairs, no lower contact prime).
The search tests the upper packet whenever the lower
one has a contact. It says nothing about larger \(c\),
non-fully-split Teichmüller classes, or arbitrary \(q\).

Replay with `python3 Yamamura/Research/check_split_fibre_finite_log.py`;
optional scan source is
`Yamamura/Research/check_split_fibre_finite_log_scan.cpp`
(compile with C++17). Lean verifies the coefficient
filter. The binomial congruence and lift-to-Hasse
computation above are written arguments.
