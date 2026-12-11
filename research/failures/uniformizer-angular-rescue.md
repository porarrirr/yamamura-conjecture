# An even-degree odd-depth product can carry the negative sign at a local square

For #1 and [the full cyclotomic reciprocity argument](../strategies/cyclotomic-uniformizer-reciprocity.md), §4. The rejected implication is that for any strict-Q3 prime square and odd tame prime $p$, even degree of $H_p$ and nonsquare $H_p(1)$ force the rational discriminant to be nonsquare over $\mathbb Q_p$. Here $H_p$ retains the factors of $S_n=F_n'$ of odd ideal depth. The pair comes from #664. The new test is the sign at 1 and its relation to the simultaneous unit equations.

At $q=7307$, $n=q^2=53392249$, $p=102299=14q+1$, we have $p<n<p^2$. Put $b=\lfloor n/p\rfloor$ and $K=\sum_{j=1}^b X^{j-1}/j$ over $\mathbb F_p$. Then $pF_n$ reduces to $(XK)^p$. The exact gcd of $S_n$ and $K$ is
$$
H=X^2+57586X+17064=(X-82597)(X-64415).
$$
Both lifts have depth one, with divided digits $93088,33108$ in that order. Thus $H_p=H$ and $H(1)=74651$ is nonsquare.

To reproduce the digits, lift each $x$ to $x^p\bmod p^2$, the Teichmüller lift, and evaluate $pF_n$ modulo $p^2$. Terms indexed by multiples of $p$ are retained at precision two. The others need only precision one after dividing by $p$, and split into $b$ full blocks of length $p$ with multiples of $p$ omitted, plus the final tail. The block multipliers are powers of $x$ since $x^p=x$ in the residue field.

Put $R=(S_n/H)\bmod K$, obtained by first reducing $X^n-1$ modulo $(X-1)HK$. The product of the remaining roots of $S_n$ is $1/H(0)$. The product of $K$ on them is $\operatorname{Res}(K,R)\operatorname{lc}(K)^{n-3-\deg R}$ by reduction in the second argument and even degree $n-3$. Frobenius fixes the product. Multiplication by the two divided digits therefore gives the normalized resultant unit
$$
56322=14956^2\pmod p.
$$
The normalized valuation is two and the external discriminant factor $n p^{-(n-1)}$ is square. This single prime can absorb a negative sign. The four shifted unit tests in §5 nevertheless force a second completely split prime with odd ideal depth at conductor $q$.

Replay the two fixed inputs and this local check with CPython 3.12.11 and python-flint 0.9.0.

```sh
uv run --no-project --python 3.12 --with python-flint==0.9.0 python Yamamura/Research/check_uniformizer_companion.py
```
