# Short rank-two windows for the two actual cyclotomic packets

Refs #1, #581, #584, #607, #637. Exploratory mathematical research; fixed target and active route unchanged.

Let \(W(T)=(\log T/\log\log T)^{11}\). Fix a root progression admitting odd roots and a finite forbidden prime set \(\mathcal S\). Every sufficiently large window starting at \(T\) of length \(O_{\mathrm{step},\mathcal S}(W(T)^{3/2})\) contains a composite odd root \(s\) in that progression for which the two **actual** cyclotomic packets at degree \(n=s^2\) have independent odd-prime-valuation vectors outside \(\mathcal S\). This guarantees distinct primes outside the list, one of odd valuation in each packet, and at least one odd valuation in the full discriminant. It does not assert two odd valuations in the full product. At arbitrarily large, recurring fixed-relative-width intervals inside Q3, an adaptation with one fixed probe gives the stronger \(O_{\mathrm{step},\mathcal S}(\sqrt{W(T)})\) bound, for windows wholly inside those intervals. For the all-block statement, #584's two-detector complete cycles cost order \(W^2\); this is a shorter existence result, not a substitute for its density statements.

## Force a first row without counting residues

Use \(D_n=\operatorname{lcm}(1,\ldots,n)\), \(S_m=(X^m-1)/(X-1)\),
\(A=\operatorname{Res}(S_s,D_nF_n)\), \(B=\operatorname{Res}(S_n/S_s,D_nF_n)\), \(J=AB\).
As in #584, the packets are positive when nonzero by complex conjugation and odd by the single-monomial reduction at 2, and \(J\) is in the squareclass of the full discriminant. The primes below give nonzero residues, so the packets are nonzero. For a Gaussian Band-2 probe \(p\) with \(x=-2\bmod p\), \(d=\operatorname{ord}_p(x)\) odd and \(p\nmid s\), the signs of \((A,J)\) are the signs of \((S_s(x),S_{s^2}(x))\). The scaling factors are squares since the two resultant input degrees are even, and reduction to the geometric sum is by the actual leading-band polynomial \(X+X^2/2\) up to Frobenius.

Choose two probes \(p_1,p_2\) from the coprime-order pool in #584, whose analytic input is its fixed-congruence version of [Matomäki's short-interval sieve](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Primesm2n2p1.pdf). They are in a common Band-2 pocket for the whole starting neighborhood, have \(d_i=\operatorname{ord}_{p_i}(-2)\) mutually coprime, and are \(p_i\asymp W(T)\) with ratio tending to 1. They are \(-1\bmod K\) where \(K\) contains all odd excluded primes and the odd primes of the root step. Refine the prescribed progression first to odd composite roots, e.g. by forcing an additional fixed odd divisor coprime to its step. Call its new step \(M_0\); the detectors have \(d_i\) coprime to \(M_0\).

Prescribe \(s=-1\bmod d_1\) by CRT. At \(p_1\),
\[
 S_s(x_1)=-x_1^{-1},\qquad S_{s^2}(x_1)=1.
\]
Since \(p_1\equiv3\bmod8\) and \(x_1\) is a square, this makes the first sign row of \((A,J)\) exactly \((-,+)\) for every such root not divisible by \(p_1\). We need only one negative full sign at \(p_2\); the sign of its lower packet may be either sign.

## Seven-point covering in the refined progression

The refined step \(M=M_0d_1\) is coprime to \(d_2\) and to both detector primes for large \(T\): their sizes are comparable, \(d_1\le(p_1-1)/2<p_2\), and \(p_1\nmid d_1\). Apply #637's square inverse-pair lattice for \(p_2\) in this progression, with orthogonal axes of length \(M\sqrt{d_2}\) and covering radius \(M\sqrt{d_2/2}\). Use the same basis direction \(w\) whose first coordinate is not divisible by the zero period \(\rho(d_2)\), but **seven** points \(v+jw\), \(-3\le j\le3\), where \(v\) is nearest the center of the square window. Width \(8M\sqrt{d_2}\) suffices. At most two \(j\)'s are singular: the period in \(j\) has all prime factors at least 5. Each of \(p_1,p_2\) divides at most one value of the first coordinate and at most one of the second: their coordinate steps are nonzero mod the respective prime, since the nonzero Gaussian basis coordinates have absolute value at most \(\sqrt{d_2}<\min(p_1,p_2)\). Thus at most six points are lost. A surviving pair is regular and unramified at both primes and has opposite full signs at \(p_2\). The negative member has \(d_2\nmid s^2\), so also \(d_2\nmid s\) and the lower packet is nonzero there.

The rows in \((A,J)\)-coordinates are therefore \((-,+)\) and \((*, -)\); in binary sign notation they span rank two. The map to \((A,B)\) is invertible since \(J=AB\). Each sign row is a combination over \(\mathbb F_2\) of actual prime-valuation columns; primes in \(\mathcal S\) have Legendre value \(+1\) at both probes by the \(-1\) congruences and quadratic reciprocity, and prime 2 has even valuations in both packets. Hence the columns outside \(\mathcal S\) have rank two. In particular neither support is empty and the supports differ, so one can choose distinct primes of odd valuation, one per packet. The two measured signs also force \(J\) to have a prime of genuinely odd valuation outside \(\mathcal S\).

Since \(d_i\ll W(T)\), the width is \(O(M_0 W(T)^{3/2})\) and fits the prime pocket for large \(T\). This proof guarantees a nearby root; it does not decide the originally prescribed root.

## Recurring smaller windows with one fixed first detector

At one sufficiently large interior Q3 seed, choose and then fix a Band-2 Gaussian probe \(p_1\) satisfying the excluded-prime congruences. Take a closed interior subinterval in the intersection of its active \(p_1\) band and the Q3 block. Integer multiples of \(\log_2 p_1\) recur arbitrarily near integers by pigeonholing, with unbounded multiplier, because \(\log_2 p_1\) is irrational. Scaling the seed interval by the resulting powers of \(p_1\) keeps it strictly inside both bands with its relative width intact. Refine the odd root progression by \(s=-1\bmod d_1\) and \(s=1\bmod p_1\); its new step \(M_0d_1p_1\) is fixed. Use #584's moving pool again, now including all primes of this fixed step in \(K\). Inside each recurring interval the #637 four-point argument gives a negative full sign at some \(p_2\) in width \(5M_0d_1p_1\sqrt{d_2}=O(\sqrt W)\). The first row persists and the same rank conclusion follows. The recurrence does not cover every dyadic block.

## Replay and limits

Exact Python tests: 2,140 progression windows (1,835 with two moving probes, 305 with one fixed), 748 actual moving and 67 fixed-first strict-Q3 windows, all five types of excluded lattice point observed, and twelve independent dense original-resultant controls for both packet signs. A moving anchor has \(s=21040977633,\ p_1=107,\ p_2=179\), with respective Band-2 depths 10 and 9. Its certified root interval of length 25440 is shorter than the full CRT cycle 28302. The fixed-first control uses \(p_1=11,\ p_2=227,\ s=3755090439\). Lean verifies row independence, distinct-support extraction and explicit anchor arithmetic; the lattice, analytic pool and discriminant linkage are in prose.

    python3 Yamamura/Research/check_gaussian_packet_rank_gap.py
    python3 scripts/verify.py

Next obligation: turn these simultaneous nearby-root conclusions into a certificate at a prescribed root, or find a different pointwise mechanism for the two actual packets.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.GaussianPacketRankGap` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.GaussianPacketRankGap` compiles under Lean 4.36 and is kernel-checked: witness row independence, distinct-support extraction, and moving-anchor arithmetic behind the shorter rank-two root windows. Registered as graph node `gaussian-packet-rank-gap-input`. The lattice, sieve, and discriminant linkage remain unformalized.
