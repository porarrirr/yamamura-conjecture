# Protect additional exact odd supports at 231² without either last packet cut

Research continuation of [#857](https://github.com/porarrirr/yamamura-conjecture/pull/857),
[#854](https://github.com/porarrirr/yamamura-conjecture/pull/854) and
[#707](https://github.com/porarrirr/yamamura-conjecture/pull/707).
Set \(n=231^2=53361\), \(L=\mathrm{lcm}(1,\ldots,n)\), \(A=LF_n\),
and \(W_d=\mathrm{Res}(\Phi_d,A)>0\).
Remove the complete \(2n\)-part to form \(W_d^\circ\). The sealed
24-packet exact cut in #857 has just one tame collision prime, 43,
coming from the order-7 and order-21 packets. This includes exclusion
of internal collisions at every other tame prime within that union.
It does **not** cover orders 17787 and 53361.

## Separating a known packet from all omitted packets

Let \(r\) be an odd prime that divides every omitted conductor.
If \(P\nmid 2n\) satisfies \((P/r)=-1\), every residue degree of
an omitted cyclotomic field at \(P\) is even. Indeed its degree is
\(\operatorname{ord}_d(P)\), and \(P^f=1\bmod r\) with
\(P^{(r-1)/2}=-1\bmod r\) forces \(f\) even. The valuation of the
integer norm in that field is a sum of the local valuations multiplied
by the residue degree. Even new geometric contacts in the omitted
packets therefore cannot cancel an odd rational valuation at \(P\).

If a known packet \(d\) is private in the sealed union and
\((W_d^\circ/r)=-1\), such a \(P\) occurs to odd exponent in \(W_d^\circ\).
Primes selected from different private packets are distinct.
The full discriminant has the squareclass of \(\prod_{d>1} W_d\):
\(F'_n=(X^n-1)/(X-1)\), \(n\) is square, \(n-1\) is divisible by 8,
and the denominator scale \(L^{n-1}\) is square.

## Five new anchored packet rows

Both omitted conductors are divisible by 3 and 7. None of the
following five packets contains a 43-contact. The table gives the
prime-to-\(2n\) residues, not unnormalized local values.

| Order \(d\) | \(r\) | \(W_d^\circ\bmod r\) | Rational \(2n\)-part |
|---:|---:|---:|---:|
| 9 | 7 | 5 | \(3^6\) |
| 11 | 3 | 2 | \(11^{10}\) |
| 99 | 7 | 5 | 1 |
| 121 | 3 | 2 | \(11^{110}\) |
| 1089 | 7 | 3 | 1 |

Write \(p^e\le n<p^{e+1}\) and \(b=\lfloor n/p^e\rfloor\).
Reduction at each degree prime is the unit-scaled
\(\sum_{k=1}^b X^{kp^e}/k\).
The finite resultant replay checks vanishing at the degree primes
only in the pure 3 and pure 11 rows, and no vanishing at 2 or 43.
For a pure \(p^a\) row in this table, write \(\pi=\zeta_{p^a}-1\).
The p-adic valuation of \(A(1)\) is one (the normalized digits are
6 mod 9, 22 mod 121, respectively); its mod-p leading polynomial
has root 1, of multiplicity at least \(p^e\). Thus
\(A(1+\pi)\equiv A(1)\bmod \pi^{\varphi(p^a)+1}\).
All terms of positive degree below \(p^e\) have coefficients divisible
by \(p\), and \(p^e>\varphi(p^a)\).
Total ramification with residue degree one gives
\(v_p(W_{p^a})=\varphi(p^a)\). These even exponents do not change any
cross-character.

For a second residue computation, at 3 the stripped band is \(X(1-X)\).
Changing \(X\) to \(X^{3^e}\) permutes the roots in the two 11-power packets,
and the product is \(\Phi_d(1)=11\equiv2\pmod3\); the common scale is
square. At 7, the band is \(X(1+4X+5X^2)\).
The quadratic's roots \(\alpha,\beta\) have sum 2 and product 3.
The recurrence \(\alpha^2=4+2\alpha\) gives
\(\alpha^3=1+\alpha\) and \(\alpha^{48}=1\).
The norms of \(\Phi_9(\alpha^k)\) for \(k=1,11,121\) are
\(5,4,5\), respectively, and the cyclotomic division identities give
the claimed residues \(5,4/5=5,5/4=3\).
The leading scale drops out in these three rows: \(5^{\varphi(d)}=1\)
in \(\mathbb F_7\) and any common unit also has sixth-power one; the exact replay
also checks the actual scale.

For orders 9 and 11 the prime can already be located explicitly.
The full stationary gcd is linear at each of the following primes.
The last column uses the coefficient normalization \(p^eF_n\).
The nonzero digit certifies exact rational discriminant valuation one.

| Order | Prime | Root mod \(P\) | Lift mod \(P^2\) | Divided digit |
|---:|---:|---:|---:|---:|
| 9 | 19 | 16 | 54 | 2 |
| 9 | 73 | 2 | 2849 | 35 |
| 11 | 15137 | 11803 | 72593718 | 6221 |

Thus the table adds **at least six distinct rational odd valuations**,
in packets disjoint from the eight witnesses in #854 and the order-21
witness of #707. With those previous certificates the lower bound is 15.
The three new protected witnesses of orders 99, 121 and 1089 have not
been identified. A complete marker-class scan (678, 1366 and 678 candidate
primes, respectively) excludes every marked contact at or below the
degree, so all three primes are above 53361. If an omitted packet contacts
one of them, it cannot
cancel parity; such a site itself would fail the local-square requirement.
Absence of such contacts is not proved. This is **not** the simultaneous
all-collision exclusion, nor a counterexample to it, nor a new absolute
packet cut.

## Replay and evidence level

```sh
python3 Yamamura/Research/check_anchor231_protected_parity.py
```

The direct modular resultants and original-coordinate lift checks use
FLINT. The Lean module checks the even-residue-degree implication and
the exact quadratic recurrence arithmetic behind the five marks; the
cyclotomic norm, p-adic valuation and pairwise-independence links are
the written argument plus the sealed #857 certificate. No endpoint
or proof-graph change.
