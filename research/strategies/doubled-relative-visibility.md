# Doubling the group tested by a relative unit

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#879](https://github.com/porarrirr/yamamura-conjecture/pull/879),
[#863](https://github.com/porarrirr/yamamura-conjecture/pull/863).
This strengthens the size range in #879 by a factor tending to four, with
no additional condition on a prime or the actual harmonic coefficients.

Let \(q\ge5\) be prime, \(n=q^2\), \(Q=p^f=kn+1\) an odd prime power,
\(\chi\) the quadratic character (zero at zero), and \(H=\mu_q\subset\mathbf F_Q^\times\).
For a generator \(b\) of \(1+q\mathbf Z/q^2\), consider
the sign of \((1-z^b)/(1-z)\) for primitive \(n\)-th roots \(z\).
As in #879 we use an odd lift of the exponent for the centered unit;
centering is a square since the roots have odd order.

**Claim.** If \(k\le n-2q+3\), this sign is negative for at least one
primitive root. In particular #879's relative word is nonzero in this range.

Suppose otherwise. Then \(\chi(1-z)\) is constant on every primitive coset
\(zH\), since the powers of \(b\) act transitively on that coset.
The key additional observation is
\[
  \chi(1+z)=\chi(1-z^2)\chi(1-z).
\]
Squaring takes a primitive coset to a primitive coset, so this sign too is
constant there. Thus the argument can use **both halves** of
\(\mu_{2n}=\mu_n\sqcup(-\mu_n)\), though the original unit is unchanged.

For \(\omega\in H\setminus\{1\}\) put
\[
 S_\omega=\sum_{z\in\mu_{2n}}\chi((1-z)(1-\omega z)).
\]
Outside \(H\cup(-H)\) every term is 1. On each exceptional coset use
\(g_\pm(t)=\chi(1\pm t)\), \(t\in H\). The sum of its correlations over
nonidentity shifts is \((\sum g_\pm)^2-\sum g_\pm^2\), by enumerating ordered
distinct pairs. The minus row has one zero and the plus row has none;
the latter has odd sum. Hence the total lower contribution over all
shifts is at least \(-(q-1)+1-q=-2(q-1)\).
Some \(\omega\) therefore satisfies \(S_\omega\ge2(n-q-1)\).

Write \(m=k/2\), an integer. The polynomial
\(P(X)=(1-X^m)(1-\omega X^m)\) has \(2m\) distinct roots in the field:
\(p\nmid m\) and the image of \(X^m\) on nonzero elements is \(\mu_{2n}\).
It has square leading coefficient \(\omega\), and its character sum is
\(1+mS_\omega\). The squarefree polynomial \(X^{2m}P(1+1/X)\)
has degree \(2m-1\), since 1 is a simple root; the substitution omits
that zero and adds the sign of \(\omega\) at zero. The
[Weil bound](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
as in #879 therefore gives
\[
  m(a-1)+1 \le (m-1)\sqrt{2mn+1},\qquad a=n-q.
\]
This is false for \(m=1\). For \(2\le m\le M=(n-2q+3)/2\), the ratio
\((a-1)+a/(m-1)\) decreases while the square root increases. At the endpoint
\[
  [M(a-1)+1]^2-(M-1)^2(2Mn+1)=q(q-1)^2M>0,
\]
contradicting the necessary inequality, including equality at the cutoff.

For the arithmetic application take strict Q3 and
\(f=\operatorname{ord}_{q^2}(p)\) odd with \(q\nmid f\), as in #879.
In its notation \(\Psi D=0\), so any actual real upper parity profile
coprime to \(\Psi\) has nonzero aggregate relative word by Bézout.
In particular this applies to a unique odd upper real place, including
one upper odd contact simultaneously with one lower odd contact at a
fully split prime. The [#861](https://github.com/porarrirr/yamamura-conjecture/pull/861)
and #863 reciprocity arguments apply unchanged: the actual paired
harmonic value is totally positive, dyadically 1 modulo 4 after square
normalization, and has even depth at the conductor prime. Another rational
prime then has a nonconstant upper parity fibre. This does not force the
second prime's rational parity, rule out a common singleton at the first
prime, or guarantee that such a seed exists for each residual root.

**Finite controls.** Run `python3 Yamamura/Research/check_doubled_visibility.py`
(Python 3.12.16, standard library). For all primes \(5\le q\le41\) and
all even \(2\le k\le q^2-2q+3\) with \(p=kq^2+1\) prime, every primitive
root is checked using the generator \(1+q\), as are the lift identity,
the lower correlation sum and the Weil inequality for each nontrivial
shift. Of 485 panels, 358 exceed the #879 cutoff. These are checks of
the finite-field theorem, not examples of harmonic contact or a Lean
proof of the field and reciprocity statements.

## Connection with the small-overlap restriction

Write $D$ for the full-depth gcd left after internal pairing in
[the two-layer reduction](fixed-prime-pair-removal.md). In the residual
range, [#881](https://github.com/porarrirr/yamamura-conjecture/pull/881)
shows that $1<D\le10^7 n+1$ forces $D=p$ for one fully split prime.
Then $Q=p\le n(n-2q+3)+1$ automatically. If this prime has exactly one
odd upper real place, or any other upper profile coprime to $\Psi$,
the doubled-field argument forces a different prime $p'$ with a
nonconstant upper parity fibre. Under a rational-square hypothesis,
$p'$ cannot have odd rational valuation in its upper layer: the two
layers would both have odd valuation, which survives internal pair removal
and would put $p'$ into $D$. In the odd residue-degree sector of the
relative reciprocity argument the upper norm parity is exactly the sum
over real places modulo 2. Thus the companion must have a nonempty
even profile, with at least two odd upper real places. A single cheap
overlap cannot account for everything, but the additional upper internal
cancellation has not been excluded.

The [Lean inequality](../../Yamamura/Research/DoubledVisibility.lean)
checks the squared contradiction for all integer parameters in the stated
range. The character-sum and local/global arithmetic steps are paper
proofs, not Lean theorems here.

### Follow-up: direct first-band obstruction

[The explicit first-band argument](cheap-overlap-explicit.md) shows that
under the two analytic estimates already isolated in #252, **every**
nontrivial total overlap at most $10^7n+1$ gives a nonsquare, not merely one
with a singleton upper profile. It uses reduction of the exact harmonic
coefficients at every prime in $(n/2,n)$ and rules out the square
hypothesis without using the companion's sign data. The unconditional
reciprocity statement above remains a separate constraint; neither
argument excludes a square with trivial overlap or general large overlap.
