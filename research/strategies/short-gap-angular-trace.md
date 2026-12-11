# Signed reciprocal angular trace at short above-degree gaps

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#24](https://github.com/porarrirr/yamamura-conjecture/pull/24)
(general trace reduction), [#171](https://github.com/porarrirr/yamamura-conjecture/pull/171),
[#615](https://github.com/porarrirr/yamamura-conjecture/pull/615), and
[#616](https://github.com/porarrirr/yamamura-conjecture/pull/616)
(reciprocal support). Target/exploration; fixed endpoint, graph,
active route, verifier and workflows unchanged.

## Exact angular formula rather than a collision-only test

Let \(n=2m+1\ge3\), \(p=n+g\) be prime, \(g=2h\ge2\), and
\(x^n=1,\ x\ne1\) in characteristic \(p\). Write \(u=x+x^{-1}\) and
\(\ell_p(X)=\sum_{j=1}^{p-1}X^j/j\). On this torsion,
\[
F_n(x)=\ell_p(x)+J_g(x),\qquad
J_g(X)=1+\sum_{j=1}^{g-1}X^{g-j}/j,
\quad x^g\ell_p(x^{-1})=-\ell_p(x).
\]
The first identity adds back the missing tail, using
\(1/(p-j)=-1/j,\ x^{p-j}=x^{g-j}\); the second reverses the full sum.

Set \(U=x^{-h}F_n(x)\), \(V=x^{h}F_n(x^{-1})\).
Writing \(C_i(u)=x^i+x^{-i}\), with \(C_0=2,C_1=u\), gives the short,
degree-\(h\) even part
\[
E_g(u)=U+V=C_h(u)+2/h+
       \sum_{i=1}^{h-1}(1/i+1/(g-i))\,C_{h-i}(u).
\]
The odd part is \(U-V=(x-x^{-1})A_g(u)\); compute its coefficients without
the circular autocorrelation of the general trace reduction. Reduce
\(X^{-h}F_n(X)\) modulo \(X^n-1\) to a symmetric exponent interval
\([-m,m]\), with coefficients \(a_j\). Then
\[
A_g(u)=\sum_{j=1}^m(a_j-a_{-j})\,B_{j-1}(u),\qquad
B_{j-1}(u)=\frac{x^j-x^{-j}}{x-x^{-1}}.
\]
The \(B_k\) are the monic sequence \(B_0=1,B_1=u\),
\(B_{k+1}=uB_k-B_{k-1}\). There is no division by zero since \(x\ne\pm1\);
alternatively this is a Laurent polynomial identity. The resulting
**actual full angular** formula, with \(S_m=1+\sum_{j=1}^m C_j\), is
\[
  \operatorname{Res}(F_n',F_n)
   =4^{-m}\operatorname{Res}\bigl(S_m,\ E_g^2-(u^2-4)A_g^2\bigr)
   \quad\text{in }\mathbb F_p.
\]
Indeed each inverse pair yields \(4UV=(U+V)^2-(U-V)^2\).
The roots of \(S_m\) are the distinct traces of those pairs by
\(x^{-m}(1+x+\cdots+x^{n-1})=S_m(x+x^{-1})\); this counts each
pair exactly once. The formula works even at singular primes, but a
zero result alone decides no local squareclass. At odd-square \(n\)
the rational discriminant has the same squareclass as the derivative
resultant, because the leading coefficient contributes the factor
\(n\), a square, and the discriminant sign is positive.

At gap two, the even part is \(u+2\) and the odd part needs only
\[
 A_2(u)=2\sum_{j=2}^m B_{j-1}(u)/(j+1).
\]
The \(j=1\) term cancels because the coefficient at exponent \(-1\)
is the sum \(1+1/n=1/2\), exactly the coefficient at exponent \(1\).
This boundary contribution is essential. For short gaps the even
part does not require the original resultant or a dense symmetric
product. Conversion to the standard power basis and resultant can
still be quadratic in \(n\) in the supplied checker; no fast asymptotic
claim is made.

## When the even part is nonzero

If \(E_g(u)\ne0\) on all nonidentity traces, one can normalize by
\(U/E_g(u)\); its inverse partner is \(1-U/E_g(u)\). The denominator
removed from the complete product is a square in the prime field
(the square of the product over the trace nodes), not just a
square in a splitting field. This distinguishes regularity from the
sign of the normalized unit. If inversion is a Frobenius power on
a relative orbit, nonzero \(E_g\) forces that orbit to be regular;
it still does not prescribe its angular sign.

For context, the finite-exception reciprocal-cut framework is
already in #616. A direct alternative torsion nonvanishing argument
uses an auxiliary Bertrand prime \(g/2<Q<g\) when \(g\ge4\):
after multiplying \(x^h E_g(x+x^{-1})\) by \(Q\) and reducing at
a prime over \(Q\), the only surviving terms are
\(x^{g-Q}+x^Q\). They cannot sum to zero on odd torsion in odd
characteristic. At \(g=2\) the only possible even-part zero is \(x=-1\),
of even order. Thus \(E_g\) has no odd torsion traces in
characteristic zero. If \(u\) were a common root of \(E_g\) and its
first \(h\) forward pullbacks under \(C_g\), its trace orbit would
repeat among at most \(h\) values. The periodic lift then has order
dividing \(g^a-1\) or \(g^a+1\) for some \(a\ge1\), hence odd, a
contradiction. Clearing a rational Bézout identity gives a finite
exceptional pool at each fixed \(g\) (no improvement to #616's height
bound is claimed).

For gaps \(2,4,6\) the explicit checker uses gcds of exact
univariate resultants against those Frobenius pullbacks. The only
potential characteristics \(p>g\) after discarding small prime
factors are none at gap 2, \(17\) at gap 4, and
\(97,197,349,7109\) at gap 6. None has \(p-g\) a square. Thus
the even part in the angular model is a unit at **every** odd-square
degree in these three gaps. This is a regularizing criterion,
not a nonsquare criterion.

## Pointwise obstruction and actual alternative witnesses

The least prime strictly above \(n\) fails at all five strict-Q3
examples below; the quoted unit is the actual derivative resultant
modulo \(p\), which represents the discriminant's class. There are
both prime-square and composite-square examples.

| \(s\) where \(n=s^2\) | least \(p>n\) | square unit | square root mod \(p\) | alternative \(p'\) | nonsquare unit mod \(p'\) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 29 | 22 | 14 | 37 | 13 |
| 7 | 53 | 15 | 11 | 61 | 33 |
| 21 | 443 | 286 | 27 | 449 | 380 |
| 79 | 6247 | 6139 | 2810 | 6257 | 3333 |
| 81 | 6563 | 1570 | 1183 | 6569 | 4444 |

A stronger initial-segment obstruction occurs at the prime-square
degree \(41^2=1681\), also strict Q3. The **first six primes above
the degree**, \(1693,1697,1699,1709,1721,1723\), all see locally square
discriminants. The respective unit residues are
\(924,1312,449,802,248,451\), with square roots
\(262,90,791,77,362,857\) in their fields. The seventh prime,
\(1733\), gives the nonsquare unit \(636\). This refutes any rule
asserting a witness among the first six, but says nothing about the
existence of arbitrarily long such initial segments.

At the same gap two, the previously known \(57^2,p=3251\)
(#625) instead has nonsquare residue 1648. Thus a degree-dependent
prime can be guaranteed to exist by taking the *first* prime above
the degree, but the necessary sign does not follow even when the
reciprocal sum is automatically a unit. The specific gap \(2\) is
also unavailable for any prime root \(s>3\), since \(s^2+2\) is
divisible by 3. No universal conclusion is drawn from the alternative
witnesses.

Singular independent check: at \(n=25,p=31\) the stationary gcd is
\((X-2)(X-4)\); the two lifts have exact valuation one and respective
unit digits 10 and 6. The complementary resultant is 1 modulo 31.
Hence the complete valuation is **two**, while the unit is **29**,
a nonsquare. This illustrates why either just detecting a zero or
just counting odd local valuations would miss an angular witness.

Exact replay uses independent ordinary and trace resultants, 148
small comparisons with SymPy's resultant, and fixed-gap integer
resultants. Lean verifies the reciprocal product identity, the
helper-prime odd torsion contradiction, residue signs, probe
primality and exact singular lifts. The finite-log reduction and
local-discriminant linkage are written mathematics; whole
resultants are externally verified, not Lean declarations.
Python 3.12.16/SymPy 1.14 exact replay: 49.74 s, 47,828 KiB.
Lean/Mathlib 4.36 verifier: 4,204 jobs and both kernel replays; all eight
harness tests; 4 direct and 3,287 transitive research imports.

```sh
python3 Yamamura/Research/check_short_gap_angular_trace.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

**Remaining:** control the sign or valuation at a degree-adaptive
prime selected from more than just proximity; the reciprocal
compression does not alone yield existence.
