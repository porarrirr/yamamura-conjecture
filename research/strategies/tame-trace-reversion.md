# All-depth stationary reversion with an exact resonance cutoff

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
[#11](https://github.com/porarrirr/yamamura-conjecture/pull/11),
[#24](https://github.com/porarrirr/yamamura-conjecture/pull/24),
[#625](https://github.com/porarrirr/yamamura-conjecture/pull/625),
[#654](https://github.com/porarrirr/yamamura-conjecture/pull/654), and
[#655](https://github.com/porarrirr/yamamura-conjecture/pull/655).
Exploration only: the endpoint, graph, route and tooling are unchanged.

## General stationary germ

Let \(R\) be the integers of an unramified \(p\)-adic extension,
with \(p\) odd. Suppose \(P,S,K\in R[Y]\) satisfy \(P'=p^a S K\)
for \(a\ge0\). Work at a representative \(z\) where \(s=S(z)\in pR\)
and \(S'(z)\) is a unit. Replace \(z\) by the unique root
\(\alpha\equiv z\bmod p\) of \(S\) to define the true value; the
calculation below does **not** lift any root or factor. If \(s=0\)
there is no correction. Otherwise put \(h=v_p(s)\) and
\[
\phi(U)=(S(z+U)-s)/U,\qquad
B_r=[U^r]\,K(z+U)\,\phi(U)^{-(r+1)}.
\]
All \(B_r\) are integral; the constant of \(\phi\) is a unit.

To derive the formula, let \(U(T)\) be the formal inverse of
\(T=U\phi(U)\). Its coefficients are integral by degree-by-degree
division by the unit \(\phi(0)\). The formal change of residue
variable \(T=U\phi(U)\) gives
\[
[T^r]\,K(z+U(T))U'(T)=B_r.
\]
Indeed the coefficient is the residue of
\(K(z+U(T))U'(T)T^{-r-1}\,dT\), which is the displayed coefficient
after substitution. Therefore
\[
\frac{d}{dT}P(z+U(T))
       =p^a(s+T)\sum_{r\ge0} B_r T^r.
\]
Integrate and evaluate at \(T=-s\); both operations are valid in the
fraction field and the evaluated series converge. Pair the term
from \(sB_{j-2}T^{j-2}\) with that from \(B_{j-2}T^{j-1}\).
Their combined coefficient is \(1/j-1/(j-1)=-1/(j(j-1))\).
Thus the exact answer is
\[
P(\alpha)=P(z)-p^a\sum_{j\ge2}
     \frac{(-s)^j}{j(j-1)}[U^{j-2}]
                 \frac{K(z+U)}{\phi(U)^{j-1}}.                 \tag{*}
\]
At \(T=-s\), the formal inverse specializes to the correct Hensel
root by uniqueness. Exact integration does not require division
by a nonunit in the input ring: extract \(p^h\) from \(s\), factor
\(j(j-1)=p^e d\) with \(d\) a unit, and use the remaining factor
\(p^{a+jh-e}\) outside. This also compensates for the \(h\) input
digits lost by extracting \(p^h\).

## Two independent finite precision cutoffs

For modulus \(p^k\) the termwise test needs only those \(j\ge2\)
satisfying
\[
       a+jh-v_p(j(j-1))<k.
\]
It is an effective finite screen: if \(M=k-a>0\), an index
\(j\ge2M\) cannot contribute. Since at most one of \(j,j-1\)
has a positive \(p\)-valuation, \(p^e\le j\) and
\(2e+1\le3^e\le j\); hence \(j-e\ge M\) for \(j\ge2M\).
For a direct tighter bound a given term's actual coefficient
may vanish too; the displayed inequality is only a necessary
condition to retain it. At \(p=3\) it recovers the exceptional
third-order term of #654.

Alternatively \(P(z+U(T))\) is integral as a power series, even if
its individual paired coefficients are not. Truncate the
**unpaired** Taylor series through \(T^J\), where
\(J=\lfloor(k-1)/h\rfloor\). At \(T=-s\) its tail is zero modulo
\(p^k\). Pairing the first \(J\) terms gives the sum \((*)\) through
\(j=J\), plus the single endpoint correction
\[
       \frac{p^a s(-s)^J}{J}\,B_{J-1},
\]
for \(J\ge1\). If \(J=0\), no unpaired correction survives.
The endpoint is essential in general: for \(p=3\),
\(P(Y)=Y^{10},S(Y)=Y,K(Y)=10Y^8,a=0,z=3,k=10\), the
truncated paired sum alone leaves 6561 modulo \(3^{10}\);
the endpoint is 52488, restoring the correct zero. This is
an integral polynomial control, deliberately not an actual
truncated-log degree.

**Actual resonance.** At the strict-Q3 square \(n=25,p=3,a=2\)
take the trace ring \(Y^2+Y-1\), \(z=Y+3\), and \(k=10\).
The ninth term in \((*)\) is \((19683,0)\) in the basis \(1,Y\),
even though nominal relative precision \(k-a\) is only 8.
The correct value is \((16235,58715)\bmod59049\); omitting
the ninth term gives \((55601,58715)\). This refutes cutting
off at the relative precision even for the actual polynomial.
It does not change the local squareclass of this degree.

## Extension to complete binomial fibres

For any \(t\mid n\), \(q=n/t\), \(p\nmid n\), write
\(G=p^a F_n\) and \(P_t(Y)=\operatorname{Res}_X(X^t-Y,G)\).
At a nonidentity \(q\)-th torsion root, this is the product
on a whole fibre \(x_i^t=Y\) and all its factors are stationary.
More strongly the polynomial identity is
\[
P_t'(Y)=p^a(1+Y+\cdots+Y^{q-1})K_t(Y),\qquad
K_t=\frac{1}{tY}\sum_i x_i(1+x_i+\cdots+x_i^{t-1})
                                      \prod_{j\ne i}G(x_j).
\]
Differentiating \(x_i^t=Y\) gives \(dx_i/dY=x_i/(tY)\);
substitute \(G'(x_i)=p^a(Y^q-1)/(x_i-1)\) and use
\((x_i-1)^{-1}=(1+\cdots+x_i^{t-1})/(Y-1)\).
The numerator of \(K_t\) is a symmetric polynomial in the
\(x_i\) and consequently an integral polynomial in \(Y\).
At \(Y=0\) all \(x_i=0\), so this polynomial has zero
constant term; \(t\) is a \(p\)-unit. Thus the same exact
reversion applies with the geometric factor of degree \(q-1\).
For \(t=s,\ n=s^2\) the nonidentity \(Y\) fibres are exactly
the entire upper packet \(S_n/S_s\), disjoint from the lower packet;
the theorem computes its local factors without picking individual
\(x_i\). It does not rule out cancellation with the lower packet.

There is also a general gain before reversion. If the normalized
depths in this fibre are \(v_1\le\cdots\le v_t\), and
\(h=v_p(z-\alpha)\ge1\), the error of each individual factor is
divisible by \(p^{a+2h}\) by stationarity. Expanding the product
difference, at least one factor is such an error; keeping the
\(t-1\) smallest capped depths gives
\[
v_p\bigl(P_t(z)-P_t(\alpha)\bigr)
 \ge a+2h+\sum_{i=1}^{t-1}\min(v_i,a+2h).
\]
Hence if every \(v_i<a+2h\), the entire leading unit of the
fibre is already independent of the lift. This is the general
binomial counterpart of the double reciprocal precision gain.

## Checks and scope

The checker uses both finite cutoffs independently and compares
with actual Hensel traces. It also computes exact integer
binomial resultants and their divided derivatives before reducing
modulo \(p^k\); one actual nonsplit \(n=21,t=3,p=41\) fibre
has lower residue degree two and normalized depth one.
A separately labeled shifted-constant \(n=25,p=31\) regression
tests a genuinely deep value of depth six and unit 30;
it is **not** a Yamamura witness. Lean verifies the finite pairing
telescoping, the safe arithmetic cutoff, and both exceptional
numeric terms; formal series reversion, local algebra linkage
and whole norm calculations are written or separately checked.
Exact Python 3.12.16/SymPy 1.14 replay: 5.98 s, 49,932 KiB,
292 independently lifted trace checks and 138 binomial fibre checks.
Lean/Mathlib 4.36 verifier: 4,196 jobs, two kernel replays, eight tests,
5 direct / 2,522 transitive research imports.

```sh
python3 Yamamura/Research/check_trace_reversion.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

**Remaining:** find, for every prescribed strict-Q3 odd square,
a prime where the contributions from the actual packets yield
a nonsquare squareclass. Arbitrary-precision recovery does not
supply that prime.
