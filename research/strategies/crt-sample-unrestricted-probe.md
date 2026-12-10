# A successful unrestricted probe on the CRT obstruction sample

At the strict-Q3 root \(s_0=45154379755893\) from
[#547](https://github.com/porarrirr/yamamura-conjecture/pull/547),
the six selected complementary quotients cannot produce a plus-one
band-two probe. This says nothing about the full second band.

The probe \(p=83\) is admissible at \(e=14\):
\(2\cdot83^{14}\le s_0^2<3\cdot83^{14}\).
Here \(83\nmid s_0\), \(s_0^2\equiv43\bmod82\), and
\[
 \frac{(-2)^{43}-1}{-3}=-1\pmod{83}.
\]
Because \(83\equiv3\pmod4\), this is nonsquare and specifically uses
the sign-free restriction removal of
[#544](https://github.com/porarrirr/yamamura-conjecture/pull/544).
Lean proves an actual odd-valuation rational prime distinct from 83
exists in the conductor product and proves the actual discriminant is
nonsquare. No numerical location of that prime is claimed.

For every \(a\ge0\), \(s=s_0 83^a\) has the same prime-to-83 part, and
the band scales to \(e=14+2a\). The Lean theorem covers this entire
tower, not just the anchor. In prose, let \(B=1952825824950\), the CRT
modulus of #547. Since \(\gcd(B,83)=1\), taking \(a\) a multiple of
\(\varphi(B)\) preserves all the listed quotient obstructions.
Irrationality of \(\log_2 83\) then yields infinitely many strict-Q3
roots on this subtower, by density of irrational rotations.
The CRT-preservation/density observation is not a Lean claim in this
module. Nor does a tower prove pointwise coverage for all roots.

Reproduce with `python3 scripts/verify.py`. The small finite-field
calculation can also be checked by evaluating
`((pow(-2,43,83)-1)*pow(-3,-1,83))%83` in Python.

## Lean verification status

`Yamamura.Research.CRTSampleUnrestricted` compiles under Lean 4.36 and is kernel-checked: the unrestricted band-two probe `83` at exponent `14` has normalized geometric residue `−1 mod 83`, forcing nonsquare actual discriminants at the CRT sample root and along the whole `s₀ · 83^a` tower including ramification. Registered as graph node `crt-sample-unrestricted-input`. The strict-Q3 subtower rotation argument remains prose.
