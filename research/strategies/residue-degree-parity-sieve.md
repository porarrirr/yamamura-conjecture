# Protect individual odd valuations by a residue-degree sieve

Scope: [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7660334701).
Endpoint exploration; notation as in [#848](https://github.com/porarrirr/yamamura-conjecture/pull/848).
The angular projection theorem of [#536](https://github.com/porarrirr/yamamura-conjecture/pull/536)
already gives a whole-product selector when its residue is negative.
Here the whole projected product is **positive**. Individual packets nevertheless
force at least eight distinct rational odd-valuation primes at the actual
strict-Q3 degree $n=231^2$. No full geometric collision census is needed.

## Local support versus norm parity

Put $L=\operatorname{lcm}(1,\dots,n)$, $A=LF_n$, and
$W_d=\operatorname{Res}(\Phi_d,A)>0$ for $d\mid n,d>1$.
Because $F_n'=(X^n-1)/(X-1)$ and the leading coefficient of $F_n$ is $1/n$,
for odd square $n$ the exact discriminant is
$$
\operatorname{Disc}(F_n)=n L^{-(n-1)}\prod_{d\mid n,\,d>1}W_d.
$$
The prefactor is a rational square. Each $W_d$ is an absolute field norm from
$\mathbb Q(\zeta_d)$. For $p\nmid n$ every prime in that field over $p$
has degree $f=\operatorname{ord}_d(p)$, the Frobenius orbit length on the
primitive $d$-th roots of unity in characteristic $p$. Thus $f\mid v_p(W_d)$.

Let $r$ be an odd prime dividing $n$ and mark the primes $p\nmid n$
for which $(p/r)=-1$. If $r\mid d$ and a prime is marked, the order of
$p\bmod d$ is even, since its image under the quadratic character is $-1$.
All such $W_d$ make even contributions to the marked prime, **even if they share the
prime with the anchor**. This allows parity isolation without a full prime-support
cut. An odd contribution at a marked prime can only come from $r$-free conductors.

Take an anchor $a$ among the $r$-free conductors, strip all degree primes from its
positive norm, and call the result $M_a$. If $(M_a/r)=-1$, some marked prime has odd
valuation in that one packet. It has odd valuation in the full discriminant if
$M_a$ has no marked common support with any other $r$-free packet. Pairwise
integer gcds test this latter condition, no matter how large the marked prime.
Apply the criterion before taking products: each such disjoint anchor provides a
different prime, even if the product of the anchor symbols is positive.
The same argument applies after removing all marked primes up to a chosen bound:
each removed odd valuation is a known witness, and a negative residual symbol
forces another above the bound.

## Eight protected witnesses at $231^2$

Take $r=11$. The complete $11$-free list is $3,7,9,21,49,63,147,441$;
the other 18 packets can be ignored **for odd valuations at marked primes**.
The replay computes all eight integer norms, strips $3,7,11$, and uses exact
gcds on all 28 pairs. The only nontrivial gcd is $\gcd(M_7,M_{21})=43$,
where both valuations are 1. The raw $M_d\bmod 11$ values, in this order, are
$2,8,1,10,1,6,8,10$. The four private negative anchors are $3,63,147,441$.
The signs of $7,21$ both turn positive after removing the shared $43$.
The whole eight-packet product has sign **+1**, so it misses all four signs.

An independent check of the packet signs uses
$6H_3(X)\equiv 2X(X-1)(X-3)\pmod {11}$.
Since $3\cdot 11^4\le n<4\cdot 11^4$, $A\bmod 11$ is a scalar multiple of
$H_3(X^{11^4})$. For $11\nmid d$, powering permutes the primitive roots and
the scalar is raised to the even degree $\varphi(d)$. The character is exactly
that of $\Phi_d(1)\Phi_d(3)$, since $\Phi_d(0)=1$. The stripped degree-prime
exponents at these eight packets are even, and the norms are 11-units, so this
also checks the signs after stripping.

| Anchor $d$ | Marked primes at most $10^6$ (all valuation 1 in $W_d$) | Residual sign |
|---|---|---|
| 3 | none | $-1$ |
| 63 | $127$ | $+1$ |
| 147 | $11173,215797$ | $-1$ |
| 441 | $7057,22051$ | $-1$ |

The low support is a gcd against the exact squarefree product of all 39,304
marked primes up to $10^6$, followed by exact divisions. The five named
primes and the three residual witnesses are pairwise distinct. Each residual
prime exceeds $10^6$ and has odd valuation in the **full** discriminant.
The residues alone do not identify those three primes. For the five named
primes the optional independent direct replay recomputes the full stationary
gcd and the depth in original root coordinates: all five are singleton contacts
of depth 1, including $p=215797>n$ with $v_p(\operatorname{Disc}(F_n))=1$.
The four below-degree rational discriminant valuations are negative odd
because of the explicit square prefactor; their $W$-valuations are 1.

## Scope and replay

This result neither proves that the three large primes are geometric singletons
nor rules out same-conductor collisions generally. The large
Bézout tests at $d=5929,53361$ are unnecessary for this result because both
conductors contain $11$, not because their common-prime gcds are known to be 1.
The direct [#853](https://github.com/porarrirr/yamamura-conjecture/pull/853)
cross-cut reached the degree-4620 half-gcd at $d=5929$ after 11 seconds but
did not produce a certificate during this run; the next $53361$ check was not reached.
For a prescribed prime square $q^2$, choosing $r=q$ omits **both** nontrivial
packets, so this selector supplies no witness there. The open problem is to
force a marked private anchor, or a different uniform obstruction, for a
prescribed strict-Q3 root; one cannot replace the local support condition by
a character product.

Python 3.12.16, python-flint 0.9.0 / FLINT 3.6.0, SymPy 1.14.0, Linux.
From repository root, using the pinned integral tensor helper of #848 and
optionally the pinned original-variable replay helper of #846:

~~~sh
curl -fsSLo /tmp/tensor848.py https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/623363f23b00f41cfdc1ba65fb51883cb81a3daa/Yamamura/Research/check_tensor_cyclotomic_collision_cuts.py
curl -fsSLo /tmp/local846.py https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/7867061406ef5363af8d8d06edb67614e682f05e/Yamamura/Research/check_ramified_collision_radicals.py
python3 Yamamura/Research/check_residue_degree_parity_sieve.py /tmp/tensor848.py --local-helper /tmp/local846.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

The two helper hashes are checked by the script. The integer tensor method is
also compared with independent direct resultants and with modular packet
values; the local replay is independent of those tensor values. Lean 4.36
proves the order/character implication, finite valuation and character
algebra, and distinct witness assignment. The cyclotomic Frobenius,
discriminant identification and large integer certificate are not Lean
formalized here.
