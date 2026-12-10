# A ramified fifth-band 19-adic angular witness

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7576202072)), #256/#272, #532. Mathematical research. The earlier two-station computations were for 19∤n. The new mixed ramified norm result of #532 lets the q-free angular test pass through all 19-divisible conductor factors, without computing their depths or units separately.

Let N=3^98 and n=N·19^(2a), a≥1. The largest 19-power below N is 19^36. Its leading two 19-digits are 5,5, and for n this same pair persists with e=36+2a. Set A=19^eF_n. The 19-free sector is the product of A over all nonidentity roots of G_N. Its complete stationary polynomial modulo 19 is
```
S=(X−7)(X−17) = X²+14X+5.
```
This follows by computing the gcd of H_5(X)=Σ_(j=1)^5 X^j/j and X^N−1, using the original N. The roots have orders 3 and 9. They lift to Teichmüller elements, hence raising to powers of 19 fixes them. Their depth-one digits in A(z)/19 are respectively 18 and 15, computed from only the two reciprocal layers with denominator valuations e and e−1. The digits are independent of a because the normalized prefix is the same and e≥2.

The complementary regular unit is computed from (G_N/S) mod H_5: reduce X^N−1 modulo H_5·S·(X−1), divide exactly by S·(X−1), then take the multiplication determinant in the degree-five quotient. This works at the two stationary reductions, since G_N is separable and G_N/S is a unit there. The product gives 3 modulo 19, up to a square from the leading scalar (even degree N−3). The tame angular residue is therefore **3·18·15=12 modulo 19**, a nonresidue. Scaling back to integral D F_n multiplies the unit by a square since the number of q-free roots N−1 is even.

By #532, every conductor containing 19 has square normalized 19-unit, even if its ramified valuation is odd. Hence the **full** normalized discriminant unit is nonsquare in Q_19 at every a≥1. This does not assume total valuation parity one, and it is not the old unramified band-5 criterion with the degree silently changed. The same sector sign also forces a witness at some different prime of nonresidue class modulo 19 by the Jacobi argument; this additional prime is not located here.

At a=5, n=351090414154352222840627193950922696516394364484511593931089 is strict Q3. The whole tower preserves its 19-unit; binary phase returns within 1/823 of this anchor give strict Q3, by exact margins verified in the checker. The most populated cell of the 823-cell partition of the first N+1 phase points yields at least ceil((N+1)/823) returns by subtracting its earliest index. Thus this is an infinite strict-Q3 family. Replay also checks a=1,5,9,64 directly for the actual digit window.

`node Yamamura/Research/check_ramified19_angular_tower.js` exact replay PASS. Lean 4.36.0 now compiles `Yamamura.Research.Ramified19AngularTower` with no `sorry`: kernel-checked angular-unit/nonresidue arithmetic, tower-window exponent recurrences, leading-band digit invariance, and exact replay dimensions. Finite-field mask factorization, Teichmuller/direct-layer computation, ramified conductor norm analysis, the strict-Q3 recurrence proof, and the actual discriminant bridge remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. No target/result/graph/workflow/verifier changes or uniform pointwise witness claim.

## Lean verification status

`Yamamura.Research.Ramified19AngularTower` compiles under Lean 4.36 and is kernel-checked: tame angular unit certificates (depth digits `18`/`15`, angular residue `12`), tower window recurrences for the `3^98 · 19^(2a)` family, leading band certificates, and replay dimensions. Registered as graph node `ramified19-angular-tower-input`. The stationary mask computation, mixed ramified conductor squareness, and uniform selection remain unformalized.
