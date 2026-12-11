# Low-depth dyadic orientation does not detect arbitrary mixed Q3 roots

Refs #1, #465, #476, #502, #659 and the proof in
[the mixed-frequency strategy](../strategies/q3-mixed-dyadic-frequency.md).

**Rejected extension.** A bounded number of dyadic digits of the actual
q-containing relative critical-value product always distinguish its
quadratic conjugate labels, as in the prime-power method.

For any fixed precision h and any odd prime q, every eligible odd square
cofactor m > 2^(h−1) suppresses every nonzero Laurent frequency of the
m-root product mod 2^h. Thus the two quadratic labels are equal at that
precision. Even the first eligible digit can vanish: the q=7 packet
at strict-Q3 n=441 has equal labels modulo 32. The q=3 packet at the
same degree has first distinct labels modulo 128. Two fixed-q families
with n=9m exhibit both behaviors at every sufficiently large scale.

Raising the precision can detect an integral coefficient but cannot
force a local nonsquare from that difference: the ratio of the two
actual labels is always a dyadic square in these mixed packets.
No claim about non-dyadic places or rational squareness follows.

Replay: python3 Yamamura/Research/check_mixed_dyadic_frequency.py.
