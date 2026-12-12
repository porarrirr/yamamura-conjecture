# Certify unfactored anchor cross-cuts by Bézout identities

Scope: [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7660104065).
Companion to [#849](https://github.com/porarrirr/yamamura-conjecture/pull/849)
and [#848](https://github.com/porarrirr/yamamura-conjecture/pull/848).
This is an exact certificate for **cross** support; it does not test
internal collisions in the large packet. In particular it does not
settle the two simultaneous conditions at \(231^2\).

## A certificate instead of a norm computation

Let \(n=231^2=53361\), \(A=L F_n\) the actual integral
harmonic polynomial, and \(M\) the prime-to-\(n\) part of
\(W_3=\operatorname{Res}(\Phi_3,A)\). Modulo \(\Phi_3\), write
\(A=a+bX\). Then \(W_3=a^2-ab+b^2\), and \(b\) is a unit
modulo \(M\) for this actual input. Put \(x=-a/b\bmod M\).
The replay checks \(\Phi_3(x)=A(x)=0\bmod M\) and the 153943-bit
anchor digest of #849. No prime factorization of \(M\) is used.

For \(d\) coprime to 3, \(\Phi_d\) and the folded \(A\)
can be used directly over \(\mathbb Z/M\).
For \(d=9m\), \(3\nmid m\), use the same branch splitting as #849:
\(\Phi_9(S)=(S^3-x)(S^3-x^2)\).
With the CRT coordinate \(X=SY\), specialize one branch \(S^3=t\)
at a time and write
\[
 A(SY)=U(Y)+S V(Y)+S^2 W(Y),\qquad
 B_t=U^3+t V^3+t^2 W^3-3t UVW\bmod\Phi_m.
\]
This is a norm only on the cubic axis. If each of the two identities
\[
 F_t\Phi_m+G_t B_t=1\quad\text{in }(\mathbb Z/M)[Y]
\]
holds, no prime factor of \(M\) can give a contact on the target
conductor: over its algebraic closure, primitive \(d\)-roots
decompose into primitive \(9\)- and \(m\)-coordinates; vanishing
at one of the roots forces \(B_t=0\) at its \(m\)-coordinate.
That would contradict the reduced Bézout identity. In the case
without the cubic factor, use the same identity with
\(\Phi_d\) and the folded \(A\).
Unlike evaluating the whole scalar norm by tensor descent, the
certificate does not require the target scalar norm residue.

## Guarding composite arithmetic

The positive check is exact: verify the computed monic output
\(D\) divides the inputs and also verify the cofactors multiply
back to \(D\). Then at **every** prime dividing the modulus,
the reduced gcd is \(D\bmod p\); its degree is unchanged
because it is monic. Thus \(D=1\) certifies exclusion and
\(D\ne1\) certifies a common root at each such prime.

A generic half-GCD failure is not evidence for a collision.
The fallback uses guarded monic Euclidean division. If a
nonzero leading coefficient exposes \(1<g=\gcd(c,M)<M\),
recurse over \(g\) and \(M/g\) with the original polynomials.
Their prime supports cover the original even if they are not
coprime; the algorithm classifies support, not valuations.
If all leading coefficients are units, the ordinary remainder
chain preserves the generated ideal at every reduction.
The Lean file proves specialization, unit normalization and
prime-support union; the arithmetic replay verifies the actual
certificates and small integer-resultant comparisons.

The implementation calls FLINT's [generic half-GCD and
modular ring API](https://flintlib.org/doc/gr_poly/index.html)
from the pinned Python-FLINT 0.9.0 / FLINT 3.6.0 x86-64 Linux
wheel. It uses the composite ring context, not a fabricated
prime-field declaration. A coefficient-domain failure is
handled by the guarded fallback, or remains unresolved if a
run does not finish. The full-modulus high-level wrapper was
observed not to finish constructing its context in a test run;
the generic ring context was created immediately after forming
the actual modulus. This is not a speed claim for either large
problem, since the half-GCD itself can be the bottleneck.

## Exact controls and current large cuts

The checker confirms 112 exact integer resultant comparisons
with repeated-prime moduli, including 107 nonunit splits
and 219 fast leaves. At the actual target \(d=1089\) both
oriented degree-110 Bézout certificates were independently
checked over the full anchor modulus in 42.94 s total in a
representative run. This confirms, rather than adds to, #849's
already established cut at 1089 by a different certificate.
The larger \(d=5929\) and \(d=53361\) are separate expensive
runs; no result for either is assumed here.

Replay:
```sh
python3 Yamamura/Research/check_anchor_bezout_cross_cut.py --targets 1089
python3 Yamamura/Research/check_anchor_bezout_cross_cut.py --targets 5929
python3 Yamamura/Research/check_anchor_bezout_cross_cut.py --targets 53361
```
The complete unresolved question is still all odd collision support,
including same-conductor contact pairs, and geometric and angular
sign constraints for the primes that survive.
