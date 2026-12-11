# Exact angular law at ramified 19 in leading Band 6

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7583570254)), #137, #202, #272, #333, #378, #387, #567. This uses the ordinary precision-two reduction and proves a specific complete angular rule, rather than a general new ramified precision theorem. The two counterposed controls have the same first two base-19 digits and the same wild exponent. No target, result, graph, workflow or verifier change.

## Hypotheses and conclusion

Let the odd square degree be \(n=m19^J\), where \(J=v_{19}(n)\ge2\), \(m\) is prime to 19, \(m\ge19\), and \(5\mid m\). Let \(e=\lfloor\log_{19}m\rfloor\), \(E=e+J\), and
\[
 u=\left\lfloor\frac{m}{19^{e-1}}\right\rfloor.
\]
Assume \(114\le u\le132\), meaning leading digit 6. Use \(H_b=\sum_{i=1}^b X^i/i\), \(S_b=\sum_{i=0}^{b-1} X^i\), and define the normalized units
\[
 U_u=19^{-2}\operatorname{Res}(\Phi_5,19H_u)\pmod {19}.
\]
The ordered list for \(u=114,\ldots,132\) is
\[
 (11,9,16,1,4,1,11,16,1,13,3,15,10,4,11,3,10,3,10).
\]
In \(\mathbb F_{19}[X]\) put \(C=X^3+9X^2+8X+6\). Then the actual rational discriminant has
\[
 v_{19}(\operatorname{disc}(F_n))=J-E(n-1)+2\cdot19^J,
 \quad
 \chi_{19}(\text{normalized unit})=
 \chi_{19}\left(U_u\operatorname{Res}(C,S_m)/3\right).
\]
Since \(J\) is even, the valuation is even. Thus a negative sign proves nonsquareness in \(\mathbb Q\), and a positive sign is a square in \(\mathbb Q_{19}\) only. The angular formula is finite: all roots of \(C\) have order 6858, so its resultant is computable by reducing \((X^m-1)/(X-1)\) in the degree-three algebra, using only \(m\bmod6858\).

## Proof

Retain only coefficients of \(19^E F_n\) at indices divisible by \(19^{E-1}\) modulo \(19^2\). The constant vanishes since \(E\ge2\). The result is \(D_u(X^{19^{E-1}})\) with \(D_u=19H_u\), and \(D_u\bmod19=H_6(X^{19})\). On the \(n\)-th roots the substitution kills the wild part since \(E-1\ge J\), permutes the tame part and has fibre size \(19^J\), except that one identity lift is omitted from the critical resultant.

The factorization
\[
 H_6(X)=16X(X^2+15X+1)C(X)\quad\bmod19
\]
has precisely two singular roots on \(\mu_m\). The quadratic is an irreducible factor of \(\Phi_5\); the cubic has no linear factor and its roots have full even order 6858, so none belongs to odd-order \(\mu_m\). The identity is regular: \(H_6(1)=11\). The two singular roots form one unramified quadratic orbit. The exact resultant of \(D_u\) at the four primitive fifth roots has valuation 2 for each recorded row (the other quadratic orbit is regular). Therefore the two singular values each have valuation 1. They and all the regular values have valuations strictly less than 2. Consequently the polynomial comparison at every root gives a quotient congruent to one modulo the local maximal ideal. Taking products in the splitting field yields a rational 1-unit. The normalized resultant has valuation \(2\cdot19^J\), and its angular class is the tame product's class, since the exponent \(19^J\) is odd and the extra identity factor's exponent is even.

For the tame angular calculation set \(A=S_m/\Phi_5\), degree \(m-5\) even. The four primitive fifth roots contribute \(U_u\). On the remaining roots reduce \(D_u\) to \(H_6\) after the Frobenius permutation. The monomial and scalar factors give square units. The quadratic factor contributes a square since for each of its two roots \(\alpha\) we have \(A(\alpha)=S_m'(\alpha)/\Phi_5'(\alpha)=m/5\) in characteristic 19. The cubic contributes \(\operatorname{Res}(C,A)=\operatorname{Res}(C,S_m)/\operatorname{Res}(C,\Phi_5)\), with no sign since \(\deg A\) is even; the denominator is 3. Restoring the prefactor \(n\,19^{-E(n-1)}\) changes the valuation by \(J-E(n-1)\) and the angular unit by a square. This proves the formula and uses neither a generic even-orbit rescue assumption nor unbounded exact arithmetic on the full degree.

## Opposite actual Q3 examples and infinite subfamilies

Take \(n=(19s)^2\) with \(s=16915\) or \(16945\). Both are strict Q3, have \(J=2\), \(e=6\), \(u=115\), and \(U_{115}=9\). The cubic resultants are 4 and 15, respectively. The normalized units are represented by 12 and 7 mod 19, giving opposite characters. In particular \(n=103288318225\) is nonsquare over \(\mathbb Q_{19}\), while \(103655022025\) is a square there. The latter is not a counterexample to the rational conjecture. Neither anchor assumes \(3\mid s\).

Both behaviors occur infinitely often with \(J=2\) and \(u=115\). Fix the residue of \(s\) modulo \(\operatorname{lcm}(6858,5,19)\) to that of the respective example, and impose \(s^2\in[115\cdot19^{e-1},116\cdot19^{e-1})\). These conditions retain the tame residue, its oddness and the required divisibilities. The logarithmic width of the interval is less than that of Q3. Irrational rotation by \(\log_2 19\) gives arbitrarily large \(e\) for which the whole scaled degree interval lies strictly in Q3, and the corresponding interval for \(s\) grows in length, so eventually contains integers in the fixed progression. Hence neither the wild exponent nor the first two digits, nor their combination with \(5\mid m\), can replace the tame period in this slice.

## Replay

```sh
python3 -m pip install python-flint==0.9.0
python3 Yamamura/Research/check_ramified_19_band_six.py
lake exe cache get
lake env lean Yamamura/Research/RamifiedNineteenBandSix.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

Lean 4.36.0 ordinary verifier PASS (4,196 jobs, two kernel replays and eight tests). Each of the 19 small norm rows is matched against an independent four-by-four companion multiplication determinant. Exact finite-field checks cover the factorization, cubic order and both angular examples. Lean checks the coefficient multiplication, Q3/leading-digit arithmetic and opposite squareclasses of the displayed unit residues; the cyclotomic norm bridge and rotation argument are the paper proof, not a linked target. Remaining gap: force at least one nonsquare local class for all Q3 odd squares, including those outside this specific ramified band and its positive-character cases.

## Lean verification status

`Yamamura.Research.RamifiedNineteenBandSix` compiles under Lean 4.36 and is kernel-checked: the Band-6 factor coefficients, the strict same-prefix examples, the universal valuation-parity dichotomy `J − (e+J)(n−1) + 2·19^J` even iff `J` even at odd `n`, and the multiplicative squareclass transfer (nonsquare times nonzero square is nonsquare). Registered as graph node `ramified-nineteen-band-six-input`. The local norm proof and the infinite-family rotation argument remain unformalized.
