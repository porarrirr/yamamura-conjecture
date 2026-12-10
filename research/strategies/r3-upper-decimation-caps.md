# Large-prime R3 collision caps for the actual degree 5103²

Refs #1 (scope comment 7579494638), #525, #537, #539, #543, #550,
and #552. The exact stage-1 harmonic checkpoint and the upper \(R_3\)
cofactor are earlier evidence. The new calculation tests complementary
actual conductors at \(n=26,040,609=5103^2=3^{12}7^2\), a strict-Q3
degree. It is an exact exclusion of specified cancellation strata,
not a proof that the full discriminant has a new prime above the cutoff.

## Pinned inputs and a canonical cubic root

Use the GMP raw upper \(R_3\) cofactor from #537:
`e807662be4d29369206517025e56f4ee098871c9d734cac8d26bfbde6aae0ab3`.
The retained stage-1 189-fold harmonic data from #525 has SHA-256
`e33a70b571159aba6b9fc6ee30d2e3c45f3eb96e9a6e40dbc66c510f18088ab5`.
All 27 projected coordinates agree with independently recomputed
original-degree harmonic inverses and LCM factors at each of the three
control primes 26,041,069, 26,041,123, and 26,041,447.

Write \(D_nF_n(Y)\equiv A+B Y\bmod\Phi_3\).
The full \(R_3=A^2-AB+B^2\) has 75,135,852 bits and its gcd with the
75,135,819-bit upper cofactor \(U\) is exactly \(U\).
Moreover \(\gcd(U,B)=1\). The program separately constructs
\(y=-A/B\bmod U\) and checks \(y^2+y+1=0\) and
\(\gcd(U,2y+1)=1\). Thus **every** prime divisor of \(U\), not just
its odd-exponent prime divisors, splits at conductor 3. The canonical
root and residue-class implications are checked abstractly in
`CubicSupportCap.lean`; GMP checks their actual numerical inputs.

## Complementary conductors

The checkpoint can be folded exactly to conductors 9 and 27. The full
225,407,556-bit \(R_9\) and 676,222,670-bit \(R_{27}\) both have gcd 1
with \(U\), including their completely split sectors. The original-degree
control covers all coefficients used here.

For a prime \(p>n\) with \(a=v_3(p-1)<j\), use #550's nonsplit
decimation with \(t=3^{j-a}\). A prime in \(U\) that divides \(R_{3^j}\)
must divide the shortened norm of
\(t+\sum_{k=1}^{n/t}Y^k/k\) at conductor \(3^a\), after denominator
clearing. The finite hull and the supplementary runs check 33 exact
shortened-norm gcds, each equal to 1, with two independent modular
root-product comparisons per row:

- \(a=1\), all \(3\le j\le12\).
- \(a=2\), all \(3\le j\le12\).
- \(a=3\), all \(4\le j\le12\).
- \(a=4,\ j=10,11,12\), and \(a=5,\ j=12\).

Consequently a shared prime of \(U\) with any complementary 7-free
conductor above \(n\) must have \(p\equiv1\bmod81\).
Therefore an above-four-billion 7-inert odd factor ensured by #537
either survives in the full discriminant or lies in the remaining
sector \(p\equiv1\bmod81\). At a 7-inert
prime, all factors with 7 dividing their conductor have even
valuation by the residue-degree argument of #536/#541. Multipliers
linking the conductor product to the discriminant are units at
\(p>n\). This is a restricted alternative, not a total survivor.

## Replay

Preserve the stage-1 checkpoint as described in #525, before later
stages overwrite it. Produce the upper raw cofactor with the
`--stage1-r3` replay in #537. From this branch:

```sh
g++ -O3 -std=c++17 -pthread Yamamura/Research/check_r3_decimation_caps.cpp -lgmpxx -lgmp -o /tmp/r3-caps
/tmp/r3-caps "$U" --checkpoint "$STAGE1"
/tmp/r3-caps "$U" --root-check "$STAGE1"
/tmp/r3-caps "$U"
for j in 3 4 5; do /tmp/r3-caps "$U" 2 "$j" 26040609; done
/tmp/r3-caps "$U" 1 3 26040609
for j in 4 5 6 7; do /tmp/r3-caps "$U" 3 "$j" 26040609; done
```

The selected hull completed in 11.4 seconds of observed wall time;
the extra \((a,j)=(3,4)\) row took 2m05s with concurrent work.
The complete checkpoint run (conductors 3, 9 and 27, including the
independent modular coefficient checks) took 5m39s. The optional
`--low-only` mode omits the last complete norm. The first unresolved
test is the complementary fully split conductor 81 and the higher
strata with \(v_3(p-1)\ge4\). No final discriminant endpoint, universal
prime selection, or numerical localization is claimed.

## Lean verification status

`Yamamura.Research.CubicSupportCap` compiles under Lean 4.36 and is kernel-checked: the canonical cubic root mechanism from norm cancellation, separation of the two branches, prime congruence of cubic roots modulo p, and the finite relative-sector stratum caps. Registered as graph node `cubic-support-cap-input`. Locating the odd-valuation prime of U outside the 81-split sector and the million-bit arithmetic remain unformalized.
