# A full-lift circular probe, at 83²

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7647351378).
Mathematical research on node `target`. Related [#687](https://github.com/porarrirr/yamamura-conjecture/pull/687), [#729](https://github.com/porarrirr/yamamura-conjecture/pull/729), and [#731](https://github.com/porarrirr/yamamura-conjecture/pull/731). No target, route, graph, workflow, or verifier change. The upper splitting and cross-layer disjointness used below are the completed exact claims of #729 (immutable head `4f06b7ca4b9bfb6520b680907b582f58e1097416`), not new assumptions about arbitrary q.

## The full-lift identity

Let q be an odd prime with q² in strict Q3, let n=q², and put (L=operatorname{lcm}(1,ldots,n)), (A=L F_n). Set (K_i=mathbb Q(zeta_{q^i})), (K_i^+) its real subfield. With (z=zeta_{q^2}), use the full-lift critical value and circular unit
[
 b=A(z)A(z^{-1})in K_2^+,qquad
 e_2=z^{-(q^2+1)/2}(1+z)in K_2^+.
]
The latter is a unit, since (Phi_{q^2}(-1)=1), and the exponent makes it fixed by inversion. It is the exact lift of the probe used in #731 in the following norm sense:
[
 N_{K_2^+/K_1^+}(e_2)
 =zeta_q^{-(q+1)/2}(1+zeta_q)=e_1.
]
Indeed the wild subgroup replaces (z) by (zeta^j) for all q-th roots (eta^j); their product is one and (prod_j(1+zeta^j)=1+z^q). Reducing the exponent of (z^q) modulo q gives the indicated exponent. Restriction identifies the wild subgroups in the two complex and real fields.

In the real Galois group of order (M=q(q-1)/2), fix a generator and record local Hilbert symbols ((b,sigma^j e_2)) as a word. Their global sum is zero by reciprocity. There are no contributions from the real places ((b) is totally positive), the prime q ((A(z)) is a unit), or the dyadic places. For the dyadic assertion let (H) denote the largest power of 2 below n. Modulo four the only surviving monomials of A have indices (H/2,H,3H/2), with the middle coefficient (u=L/H) odd and the two others twice an odd. Consequently at every unramified dyadic place
[
 A(z)/(u z^H)equiv 1+2(z^{-H/2}+z^{H/2})pmod4.
]
The same jet occurs for (z^{-1}); multiplication makes (b/u^2) congruent to 1 modulo four. This also holds in the real completions, since the unramified integral inclusions preserve divisibility by four. Such a dyadic class has trivial Hilbert pairing with every unit. This uses strict Q3, and applies directly upstairs, without first taking the wild norm of A.

For an odd fully split prime p, let (V_p) be the real valuation parity word of b and (U_p) the angular character word of (e_2), with a consistent generator and coordinate. The local word is (V_p(T^{-1})U_p(T)) in
(mathbb F_2[T]/(T^M-1)). Projection to (mathbb F_2[T]/(T^{M/q}-1)) sums the fibres; on angular words this gives the exact lower unit word of (e_1), and on valuation words the upper norm word in (K_1^+). Projection commutes with convolution. Conversely a lower-layer valuation word *lifted* to (K_2^+) repeats on q fibres, so its product with (1+T^{M/q}) vanishes. This is an exact compatibility of the two angular levels, not a separate arithmetic witness assumption.

For general q, odd primes of even residue order give even real valuations by inversion, and odd residue orders greater than one make periodic words. Commuting differences (1+T^{M/ell}) over the odd prime divisors (ellmid M) kill those periodic contributions; they are invertible in the full primary quotient for the primitive odd part. This general filtered identity does not give pointwise nonvanishing or prohibit multiple cancelling prime words.

## The actual 83² word

In this case #729 proves **all upper primes split completely**, and lower and upper rational norms are coprime. Thus the unfiltered relation already holds in the **whole** cyclic ring, of length (3403=83cdot41). The sole upper root at (p_0=978239) is 469002 (order 6889), lifted to 69951405175 with divided digit 803435, independently replaying the anchor in #687. Its valuation is one. The angular word has weight 1707, and its gcd with (T^{3403}-1) in (mathbb F_2[T]) is exactly 1. It is not merely nonzero in one selected quotient. An explicit cyclic inverse and every anchor bit are checked in Lean.

Consequently the sum of the other upper words is a unit. No proper ideal of the cyclic ring contains all of them. If exactly one other prime contributes a nonzero word, both its angular word and its parity word are units in the whole ring. In particular its rational upper valuation is odd (augment at (T=1)). This solitary-companion statement is conditional, not a count of the unknown primes.

Unconditionally, augmentation alone forces another odd upper valuation at a prime (pequiv3pmod4). On a fully split prime, (U_p(1)) is the Legendre bit of (N(e_2)=-1): with (1le a<q^2/2) as real representatives the sign of (e_2(zeta^a)) is ((-1)^a), and exactly 1701 of these representatives are odd. The anchor has augmentation one; therefore at least one further prime has both angular and valuation augmentations one. This rational valuation cannot be cancelled by the lower layer by #729. It is a prime in the progression (pequiv13779pmod{27556}). This is a different auxiliary progression from #687's mod-3 negative class; a new prime in the two conclusions may be the same prime.

There is also a direct check of the augmentation constraint. The mod-four
expression above gives `W_(q²) = Res(Φ_(q²),A) ≡ 1 mod 4`, since the
norm of the odd scalar and of the root-of-unity factor is 1 and the
trace of each of (z^{pm H/2}) is zero. The latter is the Ramanujan
sum at an exponent relatively prime to q, or the difference of the
two complete root sums at q² and q. Thus removing the odd
(978239equiv3mod4) contribution necessarily leaves another
negative-mod-four prime. The full cyclic-unit result is stronger than
this scalar check and does not require treating the scalar congruence
itself as new.

## Exact tests

The scan enumerates this split progression and transforms the actual
(1+sum_{k=1}^n X^k/k) on the full order-n grid by cyclic Bluestein.
Every p in the progression is greater than n, so no denominator is lost.
Every surviving root is checked against the direct full critical gcd
and independently lifted by literal modular Horner evaluation.
The exact arithmetic progression sieve is compared with the complete
SymPy primality list. It is not a random-p search. Through 10¹⁰ the completed run checks
**33,577 progression primes** (418.921 s), with the unique contact
`p=978239`, root 469002. Therefore there exists an unlocated prime
**p > 10¹⁰, p ≡ 13779 mod 27556**, of odd valuation in the upper norm
and the full rational discriminant. Two independent root tests and
the exact independently cross-checked progression list validate the
anchor and coverage. This prime may coincide with #687's unlocated
mod-3 witness.

Python 3.12.16, FLINT 0.9.0, SymPy 1.14.0:

```sh
python3 Yamamura/Research/check_full_lift_circular.py --unit-only
python3 Yamamura/Research/check_full_lift_circular.py --sieve-only
python3 Yamamura/Research/check_full_lift_circular.py --cap 10000000000
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Lean checks arithmetic, the full anchor circular word, its cyclic
inverse, and the solitary-companion / wild-difference algebra. The
number-field attachment and the large prime scan are written mathematics
and exact arithmetic, not kernel-computed. First unresolved: control
the actual surviving split terms or force a private odd valuation at
an arbitrary prescribed Q3 odd square.
