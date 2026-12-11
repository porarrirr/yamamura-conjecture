# All-gap reciprocal Frobenius obstruction above the degree

## Exact theorem

Let $n>1$ be odd, let $g\ge2$ be even, and let $p=n+g$ be prime.
A reciprocal collision means that some nonidentity $n$th root $z$
over $\overline{\mathbb F}_p$ has both
$F_n(z)=0$ and $F_n(z^{-1})=0$. For **every even gap $g$** there is
an effectively constructible nonzero integer $B_g$ divisible by
every reciprocal-collision prime, with
$$
                  \log |B_g|=O(g^5).
$$
Consequently $p>\exp(C g^5)$ with an absolute effective constant
rules out such a collision. Equivalently this is a pointwise
exclusion for all sufficiently small $g$ on the order of
$(\log p)^{1/5}$, with no conjecture on the existence of primes in
this range. If the orbit of any critical root is stable under
inversion, that root cannot be stationary here. In particular if
$p^f\equiv-1\pmod n$ for some $f$, then the full discriminant is a
$p$-adic **unit** at such a prime. That final condition is not
a conclusion about the unit's squareclass.

This addresses reciprocal roots, not the proper nonreciprocal
Möbius edges of #615. The earlier reciprocal work (#171, #180,
#183, #187) computes nonzero candidate resultants for selected
gaps. Here the nonzero obstruction and a polynomial logarithmic
bound hold for all gaps. The known actual exception $g=20,p=41$,
$n=21$ is retained under the bound. No claim of a universal
witness for odd-square degrees is made.

## From the finite logarithm to a rational polynomial

Put $L=\operatorname{lcm}(1,\ldots,g-1)$ and
$$
 P_g(X)=L\left(1+X^g+
       \sum_{j=1}^{g-1}\frac{X^j+X^{g-j}}{j}\right).
$$
Pairing complementary denominators in the complete finite log gives
$$
 F_n(z)+z^gF_n(z^{-1})=P_g(z)/L
 \quad\text{whenever }z^n=1.
$$
Indeed the complete finite log satisfies
$\ell_p(z^{-1})=-z^{-p}\ell_p(z)$, and the two truncated tails
become the two short sums because $z^p=z^g$. Thus a collision
has $P_g(z)=P_g(z^g)=P_g(z^{g^2})=\cdots=0$ modulo $p$, the latter
equalities by Frobenius. Since $p>g$, clearing denominators
introduces no forbidden characteristic.

For computation use $t=X+X^{-1}$, and $C_j(t)=X^j+X^{-j}$.
The degree $g/2$ trace polynomial representing $X^{-g/2}P_g(X)$
is $L C_{g/2}(t)+\sum_{j=1}^{g-1}(L/j)C_{|g/2-j|}(t)$.
The trace of Frobenius is $C_g(t)$. Composition, support gcds
and resultants may therefore work in half the degree.

## No odd torsion, and a bound on even torsion

Let $T$ be the greatest power of 2 strictly below $g$ and
write $T=2^h$. The unique denominator of greatest 2-adic
valuation is $T$; $L/T$ is a 2-adic unit. For nonpowers of 2,
$T<g<2T$ and $h\ge2$. Reduction of the cleared $P_g$ implies
that any root of unity $\zeta$ in its zero set has odd order
part dividing $D=2T-g$. This uses injectivity of reduction on
odd roots of unity: if an odd order root reduces to 1, the
geometric sum for its order reduces to an odd nonzero integer.

If $\zeta$ itself has odd order, then $\zeta^g=\zeta^{2T}$ exactly.
Divide the equation by $2(L/T)$ and reduce at 2. The term with
$j=T$ becomes $\zeta^T$. The only other contributions come from
$j=T/2$ and, when $g>3T/2$, $j=3T/2$. The two latter terms have
the same reduction $\zeta^{T/2}+\zeta^{3T/2}$, so when both are
present we get the impossible $\zeta^T=0$ in the residue field.
When only the first is present we get
$1+u+u^2=0$ for $u=\overline{\zeta}^{\,T/2}$.
Thus the odd order can only be 3.

For a primitive third root, the initial constraint also gives
$g\not\equiv0\pmod3$. The exact coefficient of $\zeta^{2g}$ in
$P_g(\zeta)/L$ is
$$
     -1+\sum_{j=1}^{g-1}\frac{w_j}{j},\qquad
     w_j=\begin{cases}2&j\equiv2g\pmod3,\\-1&\text{otherwise}.
                            \end{cases}
$$
If $g\equiv1$, each complete triple is negative by strict
convexity of $x\mapsto1/x$. If $g\equiv2$, each complete triple
is positive and the first is $2-1/2-1/3>1$, followed by a positive
last partial triple. The only tiny case $g=2$ is handled below.
Neither coefficient vanishes.

For a root of unity of even order $2^a d$, $d$ odd,
the odd part divides $D$ as before and
$v_2(D)=v_2(g)<h$. If $a>v_2(g)+1$, the root
$\rho=\zeta^D$ has exact order $2^b$ with $b\ge2$.
Then $0<v_2(1+\rho)=1/2^{b-1}<1$: multiply the terms
$1-\rho^j$ for odd $j$, which have equal valuation and product
2, and apply the same argument to $-\rho$. This makes the
$j=T$ term uniquely minimal in $P_g(\zeta)$, impossible.
Therefore any even torsion in $P_g$ has
$a\le v_2(g)+1$. After two $g$th power steps its order is odd,
so it cannot still be a zero of $P_g$.

For power-of-two gaps $g\ge8$, every coefficient is even and
$P_g/(2(L/T))$ reduces to the monomial $X^T$ modulo 2, by the
same cancellation of the two next terms, with the constant and
top terms now both divisible by 2. Thus no root of unity is
possible. For $g=4$, the primitive trace is $3t^2+4t-3$ up to
the positive integer factor previously cleared. This irreducible
primitive nonmonic quadratic (discriminant 52) has no algebraic
integer roots, whereas $t=\zeta+\zeta^{-1}$ is integral for roots
of unity. For $g=2$, $P_g=(X+1)^2$ and $-1$ maps to 1 under
squaring. This proves the torsion cut for every even gap.

## A polynomial-height certificate

There is an elementary certificate for any fixed gap: no
characteristic-zero root of $P_g$ can remain a zero through
all of the first $g+1$ points on its forward powering orbit.
Otherwise two orbit entries coincide, giving a root of unity,
contradicting the torsion cut above. Therefore for some integer
$t\in[1,g(g-1)+1]$ the resultant of $P_g$ with
$\sum_{j=1}^{g} t^{j-1}P_g(X^{g^j})$ is nonzero: each of at most
$g$ roots rules out at most $g-1$ choices of $t$. A collision
prime divides this resultant. This also gives a fully effective
fallback for the finitely many small gaps.

For the polynomial logarithmic bound use the elementary
$\log L=O(g)$ from the Chebyshev estimate and the decomposition
of the prime powers in $L$. The coefficient sum of $P_g$ is
$L(2+2H_{g-1})$, so its Mahler measure has logarithm $O(g)$.
Every root has logarithmic Weil height $O(g)$. A nonzero
algebraic root of degree at most $g$ which is not a root of
unity has height $\gg 1/(g(\log g)^3)$ by
[Voutier's effective height lower bound](https://arxiv.org/abs/1211.3110)
(with degree 1 and 2 treated separately using the positive
degree-specific Mahler bound). The third power step multiplies
height by $g^3$; hence for all sufficiently large $g$ the new
height exceeds the upper bound for a root of $P_g$.
For roots of unity the third step is already excluded above.
Thus
$$
                 B_g=\operatorname{Res}(P_g(X),P_g(X^{g^3}))
$$
is nonzero for all sufficiently large even $g$. The coefficient
sums remain $L(2+2H_{g-1})$ under substitution, and the two degrees
are $g$ and $g^4$. The standard resultant bound by the respective
coefficient norms to the opposite degrees yields
$\log |B_g|=O(g^5)$. Absorb the previously constructed finite
set of exceptional small gaps into the effective constant.
No primeness of any value of $n+g$ is assumed beyond the
conditional statement.

## Reproduction and qualifications

~~~
python3 Yamamura/Research/check_all_gap_reciprocal.py --max-gap 48 --max-s 501
PYTHONPATH=Yamamura/Research python3 -c 'from check_all_gap_reciprocal import square_scan; square_scan(256,10001)'
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

The checker uses the trace resultant as initial support and
descends modulo composite support with unit Euclidean pivots;
a nonunit pivot only splits or reduces the modulus without
dropping possible prime factors. It only certifies probable
prime proposals with proven factors via Pocklington or trial
division. Unfactored support is printed explicitly. It does
not infer a complete small-gap classification from partly
factored integers. Actual local collisions are decided by
lifting the finite log modulo $p^2$ in the small monic quotient,
and checked against direct dense actual polynomials on controls.
There is also a separate exact finite scan indexed by squared
degrees, not by the possibly incomplete factorization ledger.

The Lean module checks trace algebra, repeated powers, the
finite-field triangle, harmonic signed triple inequalities,
and the abstract powering-height step. The 2-adic argument,
Voutier estimate and actual resultant linkage are written
proofs; they are not a Lean verification of the final target.
First residual goal: force a nonsquare unit or an odd total
valuation for every prescribed odd-square degree; reciprocal
collision exclusion by itself does neither.

### Observed verification

- The independent square-degree sweep through odd root 10,001
  and all even gaps through 256 checked **79,205** exact prime
  pairs and found zero reciprocal collisions (94.17 s). The
  smaller sweep through root 2,001 and gap 128 independently
  checked 9,723 prime pairs, also with zero collisions.
- 963 direct finite-log gcd controls agree, including the
  known positive $p=41,n=21$; 70 permitted-order cyclotomic
  controls and 128 exact modular third-iterate nonvanishing
  controls. Python 3.12.16, python-flint 0.9.0 and SymPy 1.14.
- Ordinary Lean/Mathlib 4.36 verifier passed: 4,198 build jobs,
  both kernel replays and the import/axiom audit, with
  6 direct and 2,900 transitive research imports. Eight
  repository tests passed. There is no final endpoint.

## Lean verification status

`Yamamura.Research.ReciprocalDynamics` compiles under Lean 4.36 and is kernel-checked: reciprocal trace recursion and doubling, torsion propagation under repeated powers, signed harmonic triple terms, and the abstract height computation behind the all-even-gap reciprocal collision bound. Registered as graph node `all-gap-reciprocal-dynamics-input`. The 2-adic dominance argument, Voutier height bound, and discriminant linkage remain unformalized.
