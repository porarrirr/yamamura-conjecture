# Low-degree norm masks for rational parity at a prescribed prime square

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#894](https://github.com/porarrirr/yamamura-conjecture/pull/894),
and [#897](https://github.com/porarrirr/yamamura-conjecture/pull/897).
The goal here is rational parity after summing all contacts and both layers,
not a lower bound on norm size or the rank of individual ideal depths.
The [blind-contact follow-up](short-mask-blind-contact-boundary.md) improves
the degree upper bound asymptotically by a factor of two and records
a direct Band-3 witness beyond the previous finite prefix.

Let \(q\) be an odd prime, \(n=q^2\), \(L=\operatorname{lcm}(1,\ldots,n)\),
\(A=L(1+\sum_{j=1}^n X^j/j)\), and
\(R_e=\operatorname{Res}(\Phi_{q^e},A)\) for \(e=1,2\).
Put \(W=R_1 R_2\). The factors are positive: conjugate roots give products
of squared complex absolute values, and the terms at the maximal power of
\(q\) show that each factor is a unit at \(q\). Likewise both are odd, by
the unique highest power of 2 in the denominators. For a polynomial
\(B=1+8\sum_{i=1}^k u_iX^i\) put \(D(B)=\operatorname{Res}(\Phi_q,B)\);
it is positive and \(1\bmod8\), by conjugate pairing and reduction mod 8.
Call a mask admissible when \(\gcd(D(B),W)=1\).

**Exact criterion.** Set \(k=\min\{j\ge1:(j+3)^j>q\}\), which is
\((1+o(1))\log q/\log\log q\) as \(q\to\infty\).
Then \(W\) is nonsquare if and only if some admissible mask of degree
at most \(k\) has \((W/D(B))=-1\). No GRH or size bound on the
coefficients is assumed. More precisely, any individual odd valuation
at \(p>q\) can be isolated from all the other prime divisors of \(W\)
by an admissible **linear** mask. Thus silence for all linear masks
rules out odd valuations at every \(p>q\), not just split primes or
small depth. It does not address possible silence of a prescribed
finite bank of masks.

## Elementary finite-field lemma

For distinct odd primes \(p,q\), put \(Q=p^h\) and let \(\chi\) be the quadratic character of
\(\mathbb F_Q\), including \(\chi(0)=0\). For \(q\mid Q-1\) a negative
value always occurs. Otherwise there is **no** negative value exactly
when \(q\equiv p^j\pmod{Q-1}\) for some \(0\le j<h\) and
\(\chi(q)=1\). In particular a negative value occurs whenever \(Q>q\).

* When \(q\mid Q-1\), take \(\lambda\ne1\) of order \(q\). If there
  were no negative values, then for all \(t\notin\mu_q\) the identity
  \((1-t)\Phi_q(t)=1-t^q\) gives
  \(\chi(1-t)=\chi(1-\lambda t)\). The correlation
  \(\sum_t\chi((1-t)(1-\lambda t))=-\chi(\lambda)=-1\):
  dividing the two distinct linear factors maps the projective line
  bijectively to itself, and the omitted value at infinity is \(\lambda\)
  (or its inverse, with the same character). But the \(Q-q\) terms
  outside \(\mu_q\) would all contribute +1; at least two terms inside
  are zero. The sum would be at least \(Q-2q+2>0\), since \(2q\mid Q-1\).
* Otherwise \(\gcd(q,Q-1)=1\). If no negative values occur, the same
  identity gives \(\chi(1-t^q)=\chi(1-t)\) for all \(t\), including 1
  where both sides are zero. Write \(d=(p-1)/2\).
  The support of \((1-T)^{(Q-1)/2}\) is exactly the set of exponents
  with each of their \(h\) base-\(p\) digits at most \(d\), by expanding
  \(\prod_{i<h}(1-T^{p^i})^d\). On \(\mathbb F_Q^\times\) the assumed
  equality forces multiplication by \(q\) modulo \(Q-1\) to permute
  that support (unique polynomials of degree less than \(Q-1\)).
  Write \(r\) for the least positive residue of \(q\) modulo \(Q-1\).
  In particular the digits of \(r\) are at most \(d\). If their
  largest digit is \(a\ge2\), multiply by \(\lfloor d/a\rfloor+1\),
  a single allowed digit. There are no carries, some digit exceeds
  \(d\), and not all digits can be \(p-1\), since that would imply
  \(r\mid Q-1\) with \(r>1\), contrary to coprimality.
  This contradicts invariance. Thus the digits are 0 or 1.
  If two digits are 1, choose \(j\ne0\bmod h\) so that \(r\) and
  its digit rotation by an offset \(j\) share a 1. Multiply by
  \(d(1+p^j)\). In cyclic digit arithmetic there are again no carries,
  there is a digit \(p-1>d\) at the overlap, and there is a digit
  smaller than \(p-1\) because \(r\) does not consist entirely of 1's: with two or more
  digits this would contradict \(\gcd(r,Q-1)=1\). This gives another
  contradiction. Thus \(r=p^j\). Conversely in that case
  \(\chi(1-t^q)=\chi((1-t)^{p^j})=\chi(1-t)\), so every value except
  possibly \(t=1\) has positive character. At \(t=1\) the value is
  \(q\). When \(Q>q\), \(q\) cannot be congruent to a power of \(p\)
  modulo \(Q-1\): the only endpoint issue \(q=Q-1\) is impossible
  since \(Q-1\) is even.

For any such \(t\), take \(B_p(X)=\prod_{i<h}(1-t^{p^i}X)\) in
\(\mathbb F_p[X]\). Its resultant with \(\Phi_q\) is
\(N_{\mathbb F_Q/\mathbb F_p}(\Phi_q(t))\), so its character at
\(p\) is negative and the resultant is nonzero. The mask 1 gives
the positive character. Padding with zero coefficients is allowed.

This classifies the **least local degree** exactly: a polynomial
of degree at most \(k\) with constant term 1 and negative resultant
character exists if and only if one of the extensions of degree
\(1,\ldots,k\) gives a negative value. In the reverse direction,
factor the polynomial over \(\mathbb F_p\) and normalize every
irreducible factor to constant term 1. Each is such a norm mask
in its own degree, and at least one must have a negative sign.
In particular **all linear masks miss precisely**
\[
p-1\mid q-1,\qquad (q/p)=+1.
\]
When \(q\equiv3\bmod4\), no such prime can have odd valuation
in \(W\). Indeed odd rational valuation forces odd residue degree
in at least one conductor, hence odd \(\operatorname{ord}_q(p)\)
and \((p/q)=1\). But \(p-1\mid q-1\) would give
\(p\equiv3\bmod4\), making \((q/p)=-1\) by reciprocity.
Therefore **linear masks alone are complete for every**
\(q\equiv3\bmod4\). For other \(q\), only the explicit divisors
\(p-1\mid q-1\) can hide an odd rational valuation from all linear masks.


## Why the shorter degree bound applies to the actual polynomial

If \(p<q\) divides \(W\), write \(p^a\le n<p^{a+1}\) and
\(b=\lfloor n/p^a\rfloor<p\). Up to a nonzero scalar,
\(A\bmod p\) is \(\sum_{j=1}^b X^{jp^a}/j\), since only the
denominators with maximal \(p\)-depth survive. If it vanishes at a
primitive root of order \(q^e\), the \(p^a\)-th power of the root
has minimal polynomial degree \(\operatorname{ord}_{q^e}(p)\) and
is a zero of a polynomial of degree \(b-1\) after removing the
initial monomial. Hence \(\operatorname{ord}_q(p)\le p-2\), so
\(p^{p-2}>q\). For \(p\le k+2\) this gives \(p^k>q\);
for \(p\ge k+3\) it follows from the definition of \(k\).
Primes above \(q\) already satisfy \(p>q\) with degree 1.
Given any odd valuation, use the negative mask at that prime and
the constant mask 1 at all other prime divisors of \(W\). CRT on
the coefficients gives an integer mask of the asserted degree
with \(B\equiv1\bmod8\). Then \((D(B)/W)=-1\), and since
\(D(B)\equiv1\bmod4\), reciprocity gives \((W/D(B))=-1\).
Conversely a square \(W\) gives +1 for every admissible mask.

## Recovering cyclic parity rows, not only the scalar sign

Let $K=\mathbf Q(\zeta_n)$, $E=\mathbf Q(\zeta_q)$ and $M\subset E$
the unique subfield of degree $2e=2^{v_2(q-1)}$. Write
$G=\operatorname{Gal}(M/\mathbf Q)=\langle g\rangle$ and
$c=g^e$ for complex conjugation. Set
$$
 b=N_{K/M}A(\zeta_n)\ N_{E/M}A(\zeta_q),\qquad
 \alpha=b/c(b),\qquad \beta=N_{E/M}B(\zeta_q).
$$
The absolute norms of $b,\beta$ are $W,D(B)$. At a nonsplit prime
other than $q$ the decomposition group in $G$ contains $c$; hence
$\alpha$ has zero depth there and the rational valuation of $W$ is even.
The ramified prime $q$ is a unit. At each split $p\mid W$ label
$P_i=g^iP_0$ modulo $2e$. In $\mathbf F_2^e$ put
$$
 w_p(i)=v_{P_i}(b)+v_{P_{i+e}}(b)\pmod2,\qquad 0\le i<e.
$$
This is also the depth of $\alpha$ modulo two at either member.
Let $V$ be the span of the cyclic shifts of all $w_p$.

For each admissible mask form the word $z_B$ of length $e$ whose
$j$th bit is the sign bit of
$$
 \prod_{P\mid\beta}
    \chi_P(g^j\alpha)^{v_P(\beta)} .                             \tag{3}
$$
Here $\chi_P$ is the residue-field quadratic character. These are
computable without factoring ideals: on the odd finite additive group
$\mathcal O_M/\beta$ take the permutation sign of multiplication by
$g^j\alpha$ (the denominator is a unit there). Indeed over a residue
field the sign is its quadratic character by cyclicity, and along
the successive prime-power quotients the signs multiply since the
fibres have odd size and translation has positive sign. CRT gives (3).
This description asserts finite computability, not an efficient
enumeration.

By quadratic Hilbert reciprocity (3) equals
$$
 \prod_{p\mid W,\ p\text{ split in }M}
 \prod_{i=0}^{e-1}
   \big(\chi_{P_i}(\beta)\chi_{P_{i+e}}(\beta)\big)^{w_p(i-j)}.
                                                                  \tag{4}
$$
The supports of the two arguments are disjoint. At dyadic places
$\beta\equiv1\bmod8$ is square by Hensel, complex places have trivial
symbol, and at odd places the unit-versus-valuation formula applies,
including any prime above $q$. At other nonsplit primes $\alpha$ is
a unit, as shown above. This also verifies the period $e$ of the bits.

Include all $e$ rotations of each word as observations (equivalently
allow the $G$-conjugates of $\beta$). Consequently, writing
$\operatorname{span}_G$ for this cyclic span,
$$
 \operatorname{span}_G\{z_B\}=V,\qquad
 \{d:\langle d,z_B\rangle=0\ \forall B\text{ and rotations}\}=V^\perp .             \tag{5}
$$
Indeed (4) is cyclic correlation, hence the words lie in the span
of the **reflections** of the $w_p$. This span equals $V$: every
shift-invariant subspace is an ideal in
$\mathbf F_2[X]/(X^e-1)=\mathbf F_2[t]/t^e$, $t=1+X$, hence is
$(t^s)$ for some $0\le s\le e$, and reflection $X\mapsto X^{-1}$
preserves it. To see the reverse inclusion, choose the mask by the
finite-field lemma and CRT for **any** specified $p\mid W$ split in
$M$, making $D(B)$ nonsquare there and $B=1$ at every other supporting
rational prime. The local vector multiplying $w_p(i-j)$ in (4) has
odd augmentation, since the product of its signs is $(D(B)/p)$.
It is a unit in the same cyclic ring. Its correlation with $w_p$
therefore generates the entire cyclic span of $w_p$ upon shifting.

With $s=\min_p\operatorname{ord}_t w_p$
and order $e$ for zero, the observed dimension is exactly $e-s$.
It equals $e$ iff some $w_p$ has odd augmentation, equivalently $W$
is nonsquare. In fact summing the bits of one observed word gives
precisely the sign bit of $(D(B)/W)$, by (4). This explains why the
scalar version (1) has a direct proof independent of Hilbert reciprocity.

### Why the full upper filter cannot substitute for the 2-power quotient

In [#897](https://github.com/porarrirr/yamamura-conjecture/pull/897)
the upper filter also multiplies the conjugation difference by
$1-\sigma_\ell$ for every odd prime $\ell\mid q-1$,
$\sigma_\ell$ of order $\ell$. In the permutation module of a split
prime on conjugate pairs, an indicator of a whole $\ell$-orbit has
odd augmentation but is killed by this difference. Adding this
indicator changes rational parity without changing the filtered
row. This is a formal information-loss example, not an assertion
that this profile occurs for the harmonic coefficients. Summing the
$\ell$ translates instead preserves augmentation modulo two, but
does not discard valuations fixed by $\sigma_\ell$. Passing to $M$
retains odd-order Frobenius contributions and discards just the
nonsplit contributions in the 2-power field.

### Consecutive orientations

In the same field put \(b=b_Lb_U\), with the two norms from the
two conductors kept separate. Let \(w_L,w_U\) be their conjugate-pair
valuation rows at a split prime. Replacing only \(b_U\) by
\(g b_U\) changes \(w_0=w_L+w_U\) to
\(w_1=w_L+\operatorname{shift}(w_U)\). If the pair cycle length
\(e\) is even, summing \(w_0+w_1\) over even positions is the
augmentation of \(w_U\) (every upper coordinate occurs once).
This removes the lower row before taking the rational parity.
Under square \(W\), a nonzero answer at a given prime means both
layers have odd rational valuation there. The two elementary binary
identities (cyclic sum and orientation) are checked in
`Yamamura.Research.DyadicParityMasks`. The interpretation of the
masks in the number field is a paper argument.

## Verification and the outstanding search

The finite-field lemma was replayed for all 650 ordered pairs of
distinct odd primes \(p,q\le103\), with extension degrees 1–5.
For \(q=3,5,7,11,13\) the actual integer resultants give a linear
mask with negative combined sign, including cases where the lower
or upper factor alone has positive sign. These small roots are
not residual cases. Run:

```sh
python3 Yamamura/Research/check_cyclotomic_parity_masks.py
```

Python 3.12.16, python-flint 0.9.0, SymPy 1.14.0. Repeating with
`--blind-contact-max 2000000` examined all 484,297 linear-blind
pairs in that root range. The degree bound left 730 pairs, and
the two exact polynomial gcds found **no** contact in either
nontrivial conductor. This certifies that no prime at these roots
can divide the actual product while being blind to all linear
masks; it does not certify every product in that range nonsquare
or exclude such contacts at arbitrary roots. The bounded
split-depth experiment (optional `check_split_singleton_depth.py --qmax 73 --kmax 1600`) checked 2730 pairs \((q,p)\) with
\(p=1+jq^2\), found 9 contacts away from root 1, and no depths
above 1. It offers no general restriction on deep split valuations.

The proof gives a coefficient **degree** bound, not a useful
coefficient **height** bound: the existence proof chooses residues
using the prime divisors of \(W\) and implicitly assumes an odd
valuation to show completeness. To prove the conjecture one still
needs to exhibit a negative mask using the actual coefficients at
every prescribed residual root, without first assuming \(W\)
nonsquare. The exact sign can be evaluated by resultants modulo
\(D(B)\), without factoring \(W\). No uniform negative sign is
claimed. The Lean module verifies the binary row identities used
in the orientation formulation only, not the finite-field or
number-field proofs.
