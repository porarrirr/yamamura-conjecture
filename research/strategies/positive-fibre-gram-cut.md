# A positive closed Gram trace cuts off alternating real fibre covers

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7656350001). This sharpens the above-degree alternating-cover test of #828, and complements the Frobenius lift obstruction of #305/#811 and the real-probe limitation of #827. The polynomial is the actual constant-one harmonic polynomial. Target and graph unchanged.

## A single trace independent of the residue class of the prime

Let $s$ be odd, $n=s^2$, and $a\ne1$ an $s$-th root of unity. Set $F(X)=1+\sum_{j=1}^n X^j/j$ and $A=L_nF$. For the upper fibre $X^s=a$, put
$$
 H(X)=A(X)A(X^{-1}),\qquad
 G(a)=s^{-1}\operatorname{Tr}_{X^s=a}H(X).
$$
At an unramified prime $p>n$, a complete cover of the real fibre by upper marks requires $H$ to vanish on all $s$ geometric lifts of $a$: each pair $\{X,X^{-1}\}$ must contain a stationary contact. Hence $G(a)=0$ in the lower residue field. This implication does not assume that a palindromic denominator is a unit, and does not depend on $p\bmod n$ or the residue degrees. In characteristic zero every summand is $|A(x)|^2>0$ by the unit-circle nonvanishing of #826; thus $G(a)$ is totally positive in the lower **real** field. This gives a nonzero, integral lower-field obstruction with no phase selection.

More generally the polynomial
$$
 \prod_{x^s=a} (1+T\,H(x))
$$
has degree equal to the number of **uncovered real lifts** after reduction, including if some geometric pair has two stationary contacts. In characteristic zero all its coefficients are positive at every real embedding. Its first coefficient is $sG(a)$. In a field of odd residue characteristic the second coefficient is the usual difference of the squared first moment and the second power sum, divided by two. The vanishing of just the first coefficient is not sufficient for a cover.

## Explicit short coefficients

Write $h_j=\sum_{i=1}^j1/i$. Before the common denominator is squared, the autocorrelation at lag $d>0$ of $1,1,1/2,\dots,1/n$ is
$$
 C_d=\frac1d+\sum_{j=1}^{n-d}\frac1{j(j+d)}
     =\frac{1+h_{n-d}+h_d-h_n}{d}.
$$
The cyclic fibre trace selects only lags divisible by $s$. In the polynomial representing $G(a)/L_n^2$ modulo $a^s=1$, the coefficient of $a^0$ is
$$
 1+\sum_{j=1}^n\frac1{j^2}+\frac2n
$$
and for $1\le k<s$ the coefficient is
$$
 b_k=C_{sk}+C_{s(s-k)}
      =\frac{1+h_{sk}+h_{n-sk}-h_n}{k(s-k)}.
$$
In particular a short off-diagonal comparison needs only the first and last $ks$ terms, not the length-$n$ harmonic sum. The code checks the entire formula against direct contraction of the harmonic residue rows, including composite $s$.

## Two exact cuts for prime squares

Let $s=q$ be prime. A fully covered real lower fibre that carries an unmatched lower odd depth must lie over a prime dividing both
$$
  \operatorname{Res}(\Phi_q,A\bmod (X^q-1))
  \quad\text{and}\quad
  \operatorname{Res}(\Phi_q,G(X)).
$$
For the first resultant one may choose the lower contact orientation freely; the Gram element is real. These are degree-$q-1$ rather than degree-$q(q-1)$ determinants. The part coprime to $L_n$ of their gcd is 1 for $q=5,7,29,41,59,79,83,113$, checked over the integers. Therefore for each of these prescribed degrees **every** unramified site above degree with a nonempty lower folded profile retains real angular information after merge. Below degree this is already uniform by #828. This is not a first proof of nonsquareness for any of those degrees.

A second cut is particularly cheap. If the residue degree in the real lower field is maximal, namely $(q-1)/2$, a vanishing $G(a)$ entails vanishing at **every** primitive $q$-th root in the residue algebra, because Frobenius and inversion together exhaust the roots. Its cyclic coefficients must therefore all be equal modulo $p$. The gcd of the cleared differences of the first four off-diagonal coefficients, after deleting support from the coefficient denominators, excludes every above-degree candidate in this sector at the larger exact degrees listed by the checker. For safe $q=2\ell+1$ with $\ell$ prime, the only other real residue degree is 1. Combining the cut with #305/#811, a remaining above-degree alternating cover with an unmatched lower folded mark must occur at $p\equiv1\bmod q^2$: the two real-degree-one options are $p\equiv\pm1\bmod q$; relative splitting lifts them to $\pm1\bmod q^2$, and the negative one pairs the two lower depths by Frobenius, leaving no unmatched lower mark. This is a conditional reduction, not a theorem that the short coefficient gcd is always supported below degree.

The coefficient cutoff has a nonzero two-block certificate for every odd $q\ge5$, although its large divisors are not yet excluded uniformly. Put $u_k=1+h_{kq}-(h_n-h_{n-kq})$. Then $u_1>2$, since $h_q\ge3/2$ and the last $q$ terms sum to less than $1/2$. Also $0<u_2-u_1<1$ by pairing the first and last blocks termwise. Hence $(u_2-u_1)/u_1<1/2\le(q-3)/(q-1)$, giving $0<b_2<b_1<1$. All maximal-degree candidates above $q^2$ divide the nonzero numerator of $b_1-b_2$. Its denominator divides the product of the first and last $2q$ denominators and the two scalar coefficient denominators, each at most $q^2$. Thus there are at most $4q+2$ distinct prime candidates above degree in this sector, uniformly. The sharper multi-difference gcd is often 1.

### Intermediate residue degrees by Gaussian-period traces

For any real residue degree $f\mid(q-1)/2$, let $D$ be the subgroup of order $f$ in $\operatorname{Gal}(\mathbb Q(a)^+/\mathbb Q)$, and let $M$ be its fixed field. At any real ideal with that residue degree both vanishing conditions propagate to every conjugate by $D$. Therefore $p$ must divide the two rational norms in $M$ of
$$
 \operatorname{Tr}_{\mathbb Q(a)^+/M}(A(a)A(a^{-1})),
 \qquad
 \operatorname{Tr}_{\mathbb Q(a)^+/M}(G(a)).
$$
These are positive real elements and their norms have degree $(q-1)/(2f)$. This use of the trace only cuts a necessary support condition; the two norms could vanish at different places.

The checker computes them in the integral basis of Gaussian periods: for each coset $C_i$ of the preimage of $D$ in $(\mathbb Z/q)^\times$, take $\eta_i=\sum_{a\in C_i}\zeta_q^a$. They form an integral basis by grouping the integral basis $\zeta_q,\ldots,\zeta_q^{q-1}$ of the full prime-conductor field into invariant orbits. The coefficient of a nonzero exponent on a target coset in $\eta_i\eta_j$ is the number of pairs summing to that coset, divided by its size; remove the coefficient of $1$ using $1=-\sum\eta_i$. Multiplication matrices then give exact norms by fraction-free determinant. This also handles two unequal real ideals without assuming that the rational primes split in the full lower field.

At $q=239$, the projected norm pairs for real degrees 7 and 17 have no common prime above $q^2$, by integer gcd. Together with the maximal real degree 119 cut, this removes **every** nonsplit real sector for this prescribed $q^2$, without constructing the full Gram norm. If an unmatched lower folded mark could be completely covered above degree at this $q$, the only remaining sector is $p\equiv1\bmod q^2$ (as for the safe primes discussed above). The actual discriminant still needs a separate rational argument.

## Failure of the first-moment converse

At the actual $n=25$, $p=149$, the first trace vanishes at the quadratic factor $X^2+41X+1$ of $\Phi_5$. This is a relatively split upper sector. The second elementary coefficient is $71\bmod149$, and the complete stationary gcd is 1. In particular the first trace can vanish even when **every lift is uncovered**; positivity in characteristic zero is used only for nonzero characteristic-zero norms, not modular positivity.

Run Yamamura/Research/check_positive_fibre_gram_cut.py using python-flint 0.9. The optional flag --extended also checks the degree-7 projection at 239 and the first four off-diagonal coefficients at 121607; it takes longer. The Lean kernel checks the lag convolution by partial fractions, full harmonic telescoping, coefficient folding, and the sample second moment arithmetic. The real-field interpretation and support implications are written proofs.

The first unresolved uniform question is to control the simultaneous lower-contact and Gram ideals for arbitrary prescribed $q$ (or exploit the higher elementary moments). Even complete removal of alternating fibre covers would give survival of angular information, **not** odd rational degree or global Hasse incompatibility. A separate argument is required for the rational witness.
