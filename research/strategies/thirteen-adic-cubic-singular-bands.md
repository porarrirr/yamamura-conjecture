# 13-adic cubic singular bands (candidate, target / exploration)

Refs #1, #2, #11, #30, #49. Primary role: mathematical research. No change to target, active route, or graph.

## Claim

Let n be a positive odd integer with 549 | n and 13 ∤ n. Set p=13, e=floor(log_p n), m=floor(n/p^e). If m is 4 or 10, then
    v_13(disc(F_n)) = 3 - e(n-1).
In particular this is odd. For odd square n=s² the divisibility condition is precisely 183 | s, and 13 ∤ s. The result includes n=301401=549² and n=1640961=1281². The n≡1 mod4 restriction is unnecessary for the valuation formula.

## Proof candidate

Put G_n=(X^n-1)/(X-1)=F'_n and A=p^e F_n. The coefficients of A are p-integral. The discriminant equals ±n Res(G_n,F_n), since the leading coefficient is 1/n; hence its valuation equals v_p(Res(G_n,A))-e(n-1). Since p∤n, all roots of X^n-1 are simple modulo p and lift uniquely to roots of unity in a finite unramified extension of Q_p. The roots of G_n are precisely those other than 1.

Reduction modulo p gives A(X)=H_m(X^(p^e)), where H_m(X)=Σ_{i=1}^m X^i/i. Over F_13, the complete factorization, ignoring the nonzero leading scalar, is

* H_4 = X g_4, g_4 = X³-3X²+2X+4.
* H_10 = X g_10 u v, g_10 = X³+2X²-4X+4, u=X³-6X²+5X+2, v=X³-5X²+2X-2.

Each cubic is irreducible (no root in F_13). The residue class of X modulo g_4 or g_10 has exact order 549=9·61; modulo u or v its order is 2196=4·549. These claims are finite modular power checks: X^549=1 and X^183,X^9≠1 in the first two fields; X^2196=1 and X^1098,X^732,X^36≠1 in the last two. Consequently the only singular critical roots for odd n with 549|n are the three conjugate roots associated to g_m. Frobenius permutes them. All other critical values of A are units.

Let ζ be any one of the three Teichmüller roots and w=ζ^(p^(e-1)). Write r=floor(n/p^(e-1))-pm, so 0≤r≤12. Since 549|n, e≥2. Direct coefficient valuations give, modulo p²,
    A(ζ) = Σ_{k=1}^m w^(pk)/k + p Σ_{1≤i≤pm+r, p∤i} w^i/i .
Indeed the terms with v_p(j)≤e-2 are zero modulo p²; terms with v_p(j)=e are the first sum, and terms with v_p(j)=e-1 are the second. The constant p^e vanishes. No approximation to ζ in a ramified extension is involved.

Take R=(Z/169Z)[T]/(g_m(T)), using the indicated integer coefficient lifts, and let t be T in R. Since t mod13 is a nonzero element of F_(13³), t^(13³-1)≡1 mod13. Thus w0=t^(13³) is congruent to t mod13 and has order dividing 13³-1 modulo 169: (1+13b)^(13³)=1 mod169. By uniqueness of Hensel lifting, w0 is the reduction of the Teichmüller lift of t; its order is exactly 549. It suffices to evaluate at w0 because the other roots are Galois conjugates.

The following table gives the three coefficients, in the basis 1,t,t², of A(ζ)/13 modulo 13 for w=w0. Every entry is nonzero. The division by 13 is well-defined because the initial residue is zero, and any representative modulo 169 divisible coefficientwise by 13 gives the same quotient modulo 13.

| r | m=4 | m=10 |
|---|---|---|
|0| (10,2,3) | (5,1,11) |
|1| (10,11,1) | (12,10,8) |
|2| (1,0,9) | (5,1,9) |
|3| (10,5,9) | (11,12,6) |
|4| (10,2,3) | (7,1,9) |
|5| (11,9,7) | (0,10,11) |
|6| (2,1,12) | (2,0,0) |
|7| (9,7,5) | (10,3,1) |
|8| (1,1,0) | (0,7,10) |
|9| (0,10,3) | (7,7,12) |
|10| (10,5,1) | (5,1,11) |
|11| (9,0,4) | (11,5,5) |
|12| (11,12,12) | (7,8,11) |

Thus all three singular critical values have valuation exactly 1, and the resultant, the product over the roots of the monic G_n, has valuation exactly 3. This proves the formula. In particular no choice of second digit can cause extra cancellation in either band.

## Infinite families, including the hard dyadic quarter

For any e sufficiently large the interval [sqrt(m 13^e), sqrt((m+1)13^e)) contains a number of integers s congruent to 183 modulo 366 and not divisible by 13, tending to infinity with e. Every such n=s² is certified. This also supplies infinitely many squares in the unresolved dyadic quarter: because log_2 13 is irrational, the fractional parts of e log_2 13 + log_2 m are dense in [0,1). For infinitely many e, m·13^e is strictly inside a dyadic hard quarter [3·2^j/2,7·2^j/4) by a fixed relative margin. Its intersection with [m·13^e,(m+1)13^e) then contains an interval of length at least c·13^e for fixed c>0. Taking square roots leaves an interval of length tending to infinity, so the same progression argument applies.

## Verification and limits

Python 3.13 / SymPy 1.14: 4 cubic irreducibility/order checks, 52 digit evaluations (including the artificial e=1 constant case), all nonzero; full-degree direct evaluation at n=301401 and 1640961 matched the compressed formula up to the specified Frobenius conjugation. Initial slow full-degree loop timed out; the replay precomputes powers of the order-549 root, then checks two complete sums. No numerical approximations. Replay:
    python3 Yamamura/Research/check_cubic13.py

Lean/cache/standard harness not run: lean/lake/elan unavailable in the execution environment. The arithmetic parity lemma is kernel-checked in `Yamamura.Research.ThirteenAdicCubicBands`; first remaining substantive formal goal is to prove the two H_m factorizations and the finite table over ZMod 169, then connect unramified root-of-unity lifts and the resultant product. Next:
    lake exe cache get
    lake env lean Yamamura/Research/ThirteenAdicCubicBands.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The result is a scoped proof candidate, not a resolution. It gives no witness when 549∤n, 13|n or the leading digit is neither 4 nor 10. Fixed-prime coverage obstruction remains; no claim of global pointwise coverage. A next promising local step is to generalize the method to arbitrary p and odd-degree irreducible leading harmonic factors, and derive degree-dependent existence instead of fixed-prime density.
