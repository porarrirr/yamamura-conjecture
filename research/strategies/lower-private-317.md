# An independent full odd witness at 79² in the lower packet

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651363160). Complements #663's upper witness p=137303; no claim of complete collision content.

For n=6241 use p=317. The p-integral polynomial B=p F_n reduces to the degree-19 normalized harmonic polynomial on F_p. More exactly its polynomial reduction is the p-th power of that short polynomial, which gives the same gcd with the squarefree G=(X^n−1)/(X−1). The complete gcd is X−218, whose root has exact order 79. The lift 4973 in Z/(317²) is stationary and the original p-normalized harmonic value is 317·296 modulo 317², nonzero. Every other geometric critical value is a unit. The normalized critical product therefore has valuation 1 in the full rational discriminant squareclass.

Conceptually p=4·79+1 but p≠1 mod 79² gives exact Frobenius orbit length 79 on the upper conductor; the degree-19 short polynomial cannot meet such an orbit. The actual complete gcd independently checks that the lower contact is unique. This use of the small band is independent of the still pending full integer collision audit at n=6241; the witness is in the lower packet, unlike #663.

Replay `python3 Yamamura/Research/check_lower_private_317.py` and `python3 scripts/verify.py`. Python checks both full and short gcds, the lift, Horner and independent ascending p² evaluation, and exact primalities. Lean checks the displayed prime, band and digit arithmetic; the complete gcd and harmonic/orbit linkage are not formalized here.
