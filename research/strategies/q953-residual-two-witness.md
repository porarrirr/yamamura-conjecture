# Two full odd valuations and three packet-support primes at 953²

Refs [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7648645824),
[#735](https://github.com/porarrirr/yamamura-conjecture/pull/735),
[#736](https://github.com/porarrirr/yamamura-conjecture/pull/736),
[#743](https://github.com/porarrirr/yamamura-conjecture/pull/743).
This is a prescribed-degree result and an elementary deletion lemma
on actual rational valuations. It does not prove a uniform selector.

## Actual result

Let \(q=953\), \(n=q^2=908209\), and let \(W_q,W_{q^2}\) be
the two positive stationary norms from the actual harmonic
polynomial, taking the same rational squareclasses as in
#735/#736. At least **three distinct primes above \(n\)** have
an odd valuation in one or both norms. At least **two distinct
primes above \(n\)** have an odd valuation in the full rational
discriminant. One of these is \(p_*=9\,082\,091\), of exact depth one;
there is a second with \((p/(2^{953}-1))=-1\).

The symbol in this assertion is the Jacobi symbol with the
displayed composite denominator, not the reversed symbol.
The second prime is not identified. The two auxiliary
denominators are probes, not the primes in the conclusion.

## Recompute the anchor, then subtract it

Use parity vectors \(e(p)=(v_p(W_q),v_p(W_{q^2}))\bmod2\).
For each probe, take the sum of \(e(p)\) over the primes
with negative Jacobi symbol. Multiplicativity of the
symbol and coprimality of the norms to the probe justify
this operation even for an unfactored auxiliary modulus.
The signed low-prime screens place both sums entirely
above \(n\). The Mersenne probe has one signed contact
at 1907, checked below, but it contributes parity zero.
The primes \(2,q\) have unit packets by the pinned checks.

The two **above-degree** rows are supplied by the independent
exact computations in #735 and #736:
\[
 A_L=(1,0),\quad A_M=(0,1),\qquad L=L_{953},\ M=2^{953}-1.
\]
Here \(L_k\) is the Lucas sequence with \(L_0=2,L_1=1\).
Replays are pinned to the respective commits
beaacdc2220c96c0b692b5c0016f907e5b6008d7
and c3de74453fce802eaec22786896de098fe637cfe.

The third independent computation (#743) gives \(e(p_*)=(0,1)\).
Its complete gcd is linear with primitive root 6048412;
lifting this root gives 59850894917502 modulo \(p_*^2\).
The value of \(F_n\) there, divided by \(p_*\) and reduced
modulo \(p_*\), is 3292148. All other critical points
give units. The same full gcd and two independent value
evaluations are replayed in this branch.

At this prime \(L\bmod p_*=7289313\), \(M\bmod p_*=7998133\).
Euler's test yields \((L/p_*)=+1\), \((M/p_*)=-1\).
All three integers are \(3\bmod4\), so reciprocity gives
\[
 ((p_*/L),(p_*/M))=(-1,+1).
\]
In particular this one prime **cannot** explain both negative
full-discriminant aggregate signs, despite belonging to the
squareclass isolated by one of them.

After deleting \(p_*\), the two above-degree weighted sums
are \((1,1),(0,1)\), with determinant 1 in \(\mathbb F_2\).
Thus the residual valuation vectors span dimension 2:
two distinct additional primes can be chosen with independent
vectors. At least one of them has nonzero full parity.
More specifically, the residual Mersenne row has full parity 1,
so some Mersenne-negative residual prime has odd full valuation.
The discriminant has the squareclass of \(W_qW_{q^2}\) because
\(n\) is an odd square. This proves both counts.

One cannot infer a **third** full odd valuation from the two
rows alone: residual vectors \((1,1),(0,1)\), signed solely
in the first and second row respectively, realize the table
with just one residual full odd valuation. Lean checks the
general weighted determinant implication, not only the
two-coordinate numerical subtraction.

## Low-prime and verification controls

At \(u=1907\) the leading digit is 476 after clearing one
power of \(u\). The exact normalized gcd, after omitting 1,
has precisely the two simple roots 1094 and 1461 of order \(q\).
At their respective critical Teichmüller lifts 2255168 and
1542317, the divided digits of the normalized \(uF_n\) are
404 and 551. Thus this prime has depth two in the lower
packet and zero in the upper packet. This gives zero parity
even though the Mersenne symbol is negative. Its Lucas
symbol is positive. The script checks both evaluations in
the forward and reverse order independently.

Reproduce the anchor, low-prime normalization, both Jacobi
symbols, and the minimal support model with
python3 Yamamura/Research/check_q953_residual_two_witness.py
(Python 3.12 / python-flint 0.9.0). It does not recalculate
the large aggregates by itself. To do so, replay
Yamamura/Research/check_unfactored_lucas_probe.py --q 953
at the #735 pin and
Yamamura/Research/check_rational_root_probe.py --q 953 --r 2
at the #736 pin. The pure Lean module independently checks the
weighted determinant lemma, the residual determinant, the
displayed critical-lift arithmetic and Euler tests.

The remaining pointwise obligation persists: force rank, or
just one surviving odd full valuation, for each prescribed
strict-Q3 odd square. Independent rows can protect the
conclusion from removal of a known prime only once the
actual rows are certified.
