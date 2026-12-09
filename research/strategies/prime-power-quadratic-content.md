# Quadratic content reduction for a prime-power Q3 degree

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7562764319)),
#253/#361/#433/#458/#465/#472. Mathematical research, exploration.

For \(n=q^{2h}\), all nonidentity cyclotomic factors contain the
same quadratic subfield when \(q\equiv1\pmod4\). This allows an
even-degree push, with **no rational scalar factors to lose**.
The result gives both an exact content criterion and a marked
prime condition. It does not prove the condition needed uniformly.

## 1. Relative norm and its primitive integral part

Let \(q\) be prime, \(n=q^{2h}\), \(h\ge1\), and \(E=\mathbb Q(\sqrt q)\)
for \(q\equiv1\bmod4\). Put \(A_d=L F_n(\zeta_d)\),
\(L=\operatorname{lcm}(1,\ldots,n)\), and
\[
 T=\prod_{j=1}^{2h}N_{K_{q^j}/E}(A_{q^j}).
\]
Each norm is totally positive since \(E\) is real and the
relative norm can first pair complex conjugates. Its rational
norm has exactly the discriminant squareclass. No term of this
product is treated as a scalar. In \(\mathcal O_E=\mathbb Z[\omega]\),
\(\omega=(1+\sqrt q)/2\), write \(T=a+b\omega\), \(g=\gcd(a,b)>0\).
The rational content \(g\) is basis-independent and
\(T_0=T/g\) is not divisible by any rational prime in \(\mathcal O_E\).

The narrow class group of a real quadratic field of positive
prime discriminant has odd order by Gauss genus theory (its
2-rank is the number of prime discriminants minus one).
See [Stevenhagen, Rédei reciprocity, governing fields and negative Pell](https://doi.org/10.1017/S0305004121000335),
genus-theory discussion. Consequently the ordinary class group
has odd order and there is a unit of norm \(-1\), by the
real-signature exact sequence. Thus every totally positive
unit is a square: choose a generator of the free unit rank
of norm \(-1\), and its positive powers of even exponent
are precisely the totally positive units.

There is the exact equivalence
\[
 N_{E/\mathbb Q}(T)\in\mathbb Q^{\times2}
 \quad\Longleftrightarrow\quad T/g\text{ is a square in }\mathcal O_E .
\]
In fact, if the norm is square, the norm of \(T_0\) is also
square. At an inert prime \(p\), \(T_0\) cannot be divisible
by its sole prime ideal since that ideal is \(p\mathcal O_E\).
At a split prime at most one place can divide \(T_0\), since
divisibility at both would imply divisibility by \(p\).
The square norm therefore forces each split valuation even.
At ramified primes the residue degree is one and the square
norm also forces an even valuation. Thus \((T_0)\) is an
ideal square. The square root ideal is principal by odd class
number, and the remaining totally positive unit is a square.
The converse follows by norm multiplicativity.
There is also the bare rational-squareclass identity: if
\(s^2=T\overline T\), then
\((T+s)^2=(T+\overline T+2s)T\).

## 2. Consequence in the hard quarter

Suppose now \(q\equiv17\bmod24\) and \(n=q^{2h}\) lies in Q3.
Then 2 splits in \(E\) and 3 does not. The exact Q3 dyadic
digit from #465 lies in the real critical norms.
For conductors \(q^j\) with \(j\ge2\) its exponents 1 and 3
both have zero trace to \(E\), by the last \(q\)-layer.
At conductor \(q\), the automorphism of 3 acts nontrivially
on \(E\). Hence the two traces add to the rational Ramanujan
sum \(-1\). The trace calculation does not require odd
\([E:\mathbb Q]\), only transitivity on these relative real norms.
Thus \(T\equiv5\bmod8\) at **both** dyadic places.

In particular \(g\) is odd. If the discriminant is square,
the primitive part \(T/g\) is square by section 1, so
\[
                         g\equiv5\pmod8.
\]
This is an exact sufficient witness test when the rational
content is not 5 mod 8, regardless of how large the
discriminant integer is or how its primes factor.
It is a necessary congruence under the square hypothesis,
not a claim that content 5 forces a square. At all
unramified split primes its content valuation is exactly
the minimum of the two actual place valuations. In particular
this congruence can only come from true overlap of those
two labels.

## 3. A marked prime with an explicit class restriction

Choose one prime over 2 and a totally positive generator
\(\gamma\) of its odd-order narrow-class power.
Then \(N\gamma\) is a power of 2 with odd exponent: \(N\gamma=2^e\) for \(e\) odd.
Hilbert reciprocity applied to \((T,\gamma)\) gives a negative
product over odd places: \(T\equiv5\bmod8\) defines the
unramified quadratic class at 2, and \(\gamma\) has odd
valuation at just one of the two dyadic places. At odd
places \(\gamma\) is a unit, so the local symbol is its
residue character to the valuation of \(T\).

At \(p=q\), every \(A_{q^j}\) is a unit. Indeed the only
term whose denominator has \(q\)-valuation \(2h\) is the
last term of \(F_n\); after multiplying by \(L\), it has
value \(L/n\) at every \(n\)-th root, and all the other
terms are divisible by \(q\).
At \(p\ne2,q\) with even order mod \(q\), the Frobenius
order mod \(q^j\) is also even, so its cyclic decomposition
group contains complex conjugation. The norm \(K_{q^j}\to K_{q^j}^+\)
then has residue degree two; each valuation of its norm
is even. Thus those primes contribute nothing to the
negative Hilbert product. Every contributing prime
therefore has **odd order mod \(q\)** and splits in \(E\).

If a marked split column has one odd place valuation, it
is already an odd rational valuation witness. If it has
two odd place valuations, its negative column sign is
\[
 \left(\frac{\gamma_1\gamma_2}{p}\right)
 =\left(\frac{2}{p}\right)=-1 .
\]
It follows that under a square discriminant some marked
prime has two odd places and satisfies \(p\equiv3,5\bmod8\)
as well as odd order mod \(q\). This is not a claim that
the normalized angular unit at such a prime is nonsquare.
The equivalent global content condition refines the
pair-support constraint: the squarefree part of \(g\)
must have total sign \(+1\) under \((-1/\cdot)\) and
\(-1\) under \((2/\cdot)\).

## 4. Exact checks

Actual Q3 degrees \(41^2\) and \(113^2\) have explicit
dyadic generators \((7+\sqrt{41})/2,(11+\sqrt{113})/2\)
of norm 2. The exact below-degree marked computations
use 12 and 51 eligible gcds respectively. The only
eligible odd-depth root in each is linear, depth one,
at \(p=83\) and \(p=227\), respectively; both ratio
characters for the relevant generator are \(+1\),
so neither accounts for the negative Hilbert product.
At primes between \(n/2\) and \(n\), the leading band
is a monomial and has no zero. Thus a marked prime
above degree is forced for both actual examples.

For \(41^2\) the exact relative norms have coefficient
bit sizes 2048003 and 2048002 in total, with \(g=1\).
The calculation uses \(O(\log [K_d:E])\) products in the
cyclotomic quotient per conductor: double an orbit
product by its shifted conjugate, then multiply by one
extra conjugate for odd lengths. Extract \(a,b\) using
the quadratic Gauss sum (and compare the whole reduced
polynomial with the integral-basis expression).
Thus \(41^2\) has **no paired split support at any prime**
and the above-degree marked prime must have odd rational
valuation. This is not a claim of a new solved degree.
The content test takes about a minute on the pinned local
Python/flint environment.

Replay: python3 Yamamura/Research/check_quadratic_dyadic_content.py
(SymPy/python-flint), optionally --content for the large
exact integral calculation; lake exe cache get;
python3 -m unittest discover -s tests; python3 scripts/verify.py.
Lean checks the norm form, product form and dyadic content
residue identity, not the class-group or Hilbert bridges.

The outstanding uniform obstruction is to exclude content
\(5\bmod8\), or prove nonsquareness of the actual primitive
part even when that content occurs. A selected pair need
not itself yield rational nonsquareness.

## Lean verification status

`Yamamura.Research.QuadraticDyadicContent` compiles under Lean 4.36 and is kernel-checked: integral quadratic norm form `N(a+bω) = a²+ab−cb²`, multiplication coefficient form, explicit norm-one square descent `(t+s)² = (t+u+2s)t`, and the mod-8 content condition `g·a² ≡ 5 ⇒ g ≡ 5` by exhaustive `ZMod 8` decide. Registered as graph node `quadratic-dyadic-content-input`. CM, genus, and Hilbert bridges remain unformalized.
