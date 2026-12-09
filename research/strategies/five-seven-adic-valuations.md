# Exact 5-adic and 7-adic Discriminant Valuations via Binomial Taylor Expansion

## Summary of results

For the truncated logarithmic polynomial
$$F_n(X) = 1 + \sum_{k=1}^{n} \frac{X^k}{k} \in \mathbb{Q}[X], \qquad G_n(X) = F_n'(X) = \sum_{k=0}^{n-1} X^k = \frac{X^n - 1}{X - 1},$$
we establish:

1. **Exact binomial Taylor identity (formalized in Lean 4):**
   $$F_n(1 + X) = (1 + H_n) + \sum_{j=1}^n \binom{n}{j} \frac{X^j}{j}, \qquad H_n = \sum_{k=1}^n \frac{1}{k}.$$
2. **Unique minimum valuation in the ramified cyclotomic cluster (formalized in Lean 4):**
   For every odd prime $p$, every $n = d p^a$ with $p \nmid d$ and $a \ge 1$, and every primitive $p^r$-th root of unity $\xi$ ($1 \le r \le a$, uniformizer $\pi = \xi - 1$ with $v_p(\pi) = 1/\phi(p^r)$), the term $j = p^r$ strictly minimizes $v_p\!\left(\binom{n}{j}\frac{\pi^j}{j}\right)$ over $1 \le j \le n$, with non-integer value $(a - 2r + 1) + \frac{1}{p-1}$. Hence there is never cancellation with $1 + H_n \in \mathbb{Q}$, and
   $$v_p(F_n(\xi)) = \min\!\left(v_p(1 + H_n),\; a - 2r + 1 + \frac{1}{p - 1}\right).$$
3. **Zero-odd-order-root property for $p \in \{3, 5, 7\}$ ($p = 5$ formalized in Lean 4):**
   For $p \in \{3, 5, 7\}$ and every $1 \le m \le p - 1$, every nonzero root $\alpha \ne 1$ of $H_m(x) = \sum_{j=1}^m j^{-1} x^j$ over $\overline{\mathbb{F}}_p$ has **even** multiplicative order. Hence $\gcd(G_d, H_m) = 1$ in $\mathbb{F}_p[x]$ for every odd $d$ with $p \nmid d$.
4. **Zero-exception $5$-adic theorem ($J_5$ formalized in Lean 4):**
   Since $J_5 = \{k \ge 1 : v_5(H_k) \ge 1\} = \{4, 20, 24\}$ contains **no odd integers**, every odd $n = d \cdot 5^a$ ($5 \nmid d, a \ge 1$) satisfies $v_5(1 + H_n) \le -a$, giving
   $$v_5(\operatorname{disc}(F_n)) \equiv v_5(n) \pmod 2.$$
   In particular, **every** $n \equiv 1 \pmod 4$ with $v_5(n)$ odd has $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ (zero exceptions).
5. **Zero-exception $7$-adic theorem:**
   The 7-adic harmonic tree $J_7$ has 13 elements, of which only 5 odd elements satisfy $d \equiv 3 \pmod 4$: $d \in \{295, 299, 14675, 16731, 16735\}$, all with $v_7(H_d) = 1$ and $7d \notin J_7$. For $a \ge 3$, $v_7(H_{d \cdot 7^a}) = 1 - a$ still forces $N_{\text{odd}}(a, h) = 0$; for $a = 1$, direct computation gives $1 + H_{7d} \equiv 4, 5, 5, 6, 6 \not\equiv 0 \pmod 7$. Thus **every** $n \equiv 1 \pmod 4$ with $v_7(n)$ odd has $v_7(\operatorname{disc}(F_n)) \equiv 1 \pmod 2$, so $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ (zero exceptions).
6. **Degree-dependent $m = 2$ witness for odd squares:**
   For any odd $n \ge 5$ and any prime $p \ge 5$ with $2 p^e \le n < 3 p^e$ and $p \nmid n(2^n + 1)$,
   $$\left(\frac{\operatorname{disc}(F_n)}{p}\right) = \left(\frac{n \cdot (2^n + 1)/3}{p}\right).$$
   For odd squares $n = s^2$, this reduces to $\left(\frac{(2^n + 1)/3}{p}\right)$, where $(2^n + 1)/3 \equiv 3 \pmod 8$ is never a rational square. Among all odd squares $s^2 \le 40401$ surviving the 2-adic test, only $n = 25$ lacks a nonsingular $m = 2$ prime witness in $(n/3, n/2]$ (and $n = 25$ has a singular witness at $p = 11$ with $v_{11}(\operatorname{disc}(F_{25})) = -23$).

## Proofs

### 1. Exact binomial Taylor identity
Since $F_n'(1 + X) = \frac{(1 + X)^n - 1}{X} = \sum_{j=1}^n \binom{n}{j} X^{j-1}$ and $F_n(1) = 1 + H_n$, integrating term by term (or inducting on $n$ using $(j+1)\binom{n+1}{j+1} = (n+1)\binom{n}{j}$ and Pascal's identity) yields
$$F_n(1 + X) = (1 + H_n) + \sum_{j=1}^n \binom{n}{j} \frac{X^j}{j}.$$

### 2. Unique minimum valuation in the ramified cluster
Let $p \ge 3$ be prime, $n = d p^a$ ($p \nmid d$, $a \ge 1$), and $1 \le r \le a$. Let $\xi$ be a primitive $p^r$-th root of unity and $\pi = \xi - 1$, so $v_p(\pi) = \frac{1}{p^{r-1}(p-1)}$.
For $j = p^r$, $(p^r - 1)!\binom{n-1}{p^r-1} = \prod_{i=1}^{p^r-1}(n-i)$ and $v_p(n - i) = v_p(i)$ for $1 \le i < p^r \le p^a \mid n$, so $p \nmid \binom{n-1}{p^r-1}$, hence $v_p\!\left(\binom{n}{p^r}\right) = a - r$ and
$$v_p\!\left(\binom{n}{p^r} \frac{\pi^{p^r}}{p^r}\right) = a - 2r + \frac{p}{p - 1} = (a - 2r + 1) + \frac{1}{p - 1}.$$
For any $1 \le j \le n$ with $j \ne p^r$, let $s = v_p(j)$. From $j\binom{n}{j} = n\binom{n-1}{j-1}$ we have $v_p(\binom{n}{j}) \ge \max(0, a - s)$:
- If $s < r$: $a - 2s + \frac{j}{p^{r-1}(p-1)} > a - 2(r-1) = (a - 2r + 1) + 1 > (a - 2r + 1) + \frac{1}{p-1}$.
- If $s = r$: since $j \ne p^r$, $j \ge 2 p^r$, so $a - 2r + \frac{j}{p^{r-1}(p-1)} \ge a - 2r + \frac{2p}{p-1} > (a - 2r + 1) + \frac{1}{p-1}$.
- If $s > r$: write $k = s - r \ge 1$. Then $j \ge p^s$, and $(2k+1)(p-1) < p^{k+1} - 1$ for all $p \ge 3, k \ge 1$, giving $\max(0, a-s) - s + \frac{p^s}{p^{r-1}(p-1)} > (a - 2r + 1) + \frac{1}{p-1}$ whether $s \le a$ or $s > a$.

Since $v_p(1 + H_n) \in \mathbb{Z}$ while $(a - 2r + 1) + \frac{1}{p-1} \notin \mathbb{Z}$, the ultrametric inequality is exact:
$$v_p(F_n(\xi)) = \min\!\left(v_p(1 + H_n),\; a - 2r + 1 + \frac{1}{p - 1}\right).$$

### 3. Exact $p$-adic valuation of $\operatorname{disc}(F_n)$ for $p \in \{3, 5, 7\}$
Let $q = p^e \le n < p^{e+1}$ and $m = \lfloor n / q \rfloor \in \{1, \dots, p-1\}$.
Factor the nontrivial $n$-th roots of unity as $\theta = \omega \xi$ ($\omega^d = 1, \xi^{p^a} = 1$).
- **Unramified cluster ($\omega \ne 1$):** Since $a \le e$, $\theta^q = \omega^q$, so $q F_n(\theta) \equiv H_m(\omega^q) \pmod{\mathfrak{p}}$. For $p \in \{3, 5, 7\}$, every nonzero root $\alpha \ne 1$ of $H_m \pmod p$ has even multiplicative order:
  - $p = 3$: none ($H_1 = x$, $H_2 = -x(x-1)$).
  - $p = 5$: $H_2 = 3x(x+2)$ (order 4); $H_3 = 2x(x+1)(x-2)$ (orders 2, 4); $H_4 = 4x(x-1)(x^2-x+1)$ (order 6).
  - $p = 7$: $H_2$ (order 6); $H_3$ (order 48); $H_4$ (orders 2, 6); $H_5$ (order 2400); $H_6$ (orders 6, 6).
  Since $d$ is odd and $p \nmid d$, $\omega^q$ has odd order $> 1$, so $H_m(\omega^q) \not\equiv 0 \pmod{\mathfrak{p}}$ and $v_p(F_n(\omega \xi)) = -e$. Summing over all $(d-1)p^a$ pairs contributes $-(d-1)p^a e$, which is even.
- **Ramified cluster ($\omega = 1, \xi \ne 1$):** Summing $\phi(p^r) v_p(F_n(\xi))$ over $r = 1, \dots, a$ gives
  $$v_p(\operatorname{disc}(F_n)) = a - (d-1)p^a e + \sum_{r=1}^a p^{r-1}(p-1) \min\!\left(h,\; a - 2r + 1 + \frac{1}{p-1}\right), \quad h = v_p(1 + H_n).$$
  Modulo 2, this simplifies to
  $$v_p(\operatorname{disc}(F_n)) \equiv a + \#\{1 \le r \le a : 2r \ge a + 2 - h\} \pmod 2.$$

### 4. Zero exceptions at $p = 5$ and $p = 7$
- **$p = 5$:** Using $H_{5k+r} = H_k/5 + S_5(5k+r)$ with $v_5(S_5(N)) \ge 0$, any $n \ge 1$ with $v_5(H_n) \ge 1$ lies in the finite tree $J_5 = \{4, 20, 24\}$. Since every element of $J_5$ is even, every odd $d$ satisfies $v_5(H_d) \le 0$, hence $v_5(H_{d \cdot 5^a}) \le -a$ and $h = v_5(1 + H_{d \cdot 5^a}) \le -a < -a + 2$, so the ramified odd count is $0$ and $v_5(\operatorname{disc}(F_n)) \equiv a \pmod 2$.
- **$p = 7$:** The finite 7-ary harmonic tree $J_7$ has 13 elements: $\{6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728\}$. For $n = d \cdot 7^a \equiv 1 \pmod 4$ with $a$ odd, $d \equiv 3 \pmod 4$, leaving only $d \in \{295, 299, 14675, 16731, 16735\}$, all with $v_7(H_d) = 1$ and $7d \notin J_7$. Hence $v_7(H_{7d}) = 0$, so for $a \ge 3$ we have $h = v_7(1 + H_{d \cdot 7^a}) = -(a-1)$ and $a + 2 - h = 2a + 1 > 2r$ (odd count $0$). For $a = 1$, exact computation modulo 7 gives $1 + H_{7d} \equiv 4, 5, 5, 6, 6 \not\equiv 0 \pmod 7$, so $h = 0$ and $a + 2 - h = 3 > 2(1)$ (odd count $0$).

## Verification status

- **Lean 4.36 (`Yamamura/Research/FiveAdicValuation.lean`):** Compiled, replayed via `leanchecker`, and audited with `python3 scripts/verify.py` (0 warnings, 0 errors, standard axioms only). Proves:
  - `derivative_truncatedLog`, `truncatedLog_comp_one_add`
  - `binomial_taylor_val_eq_at_prime_pow`, `binomial_taylor_val_strict_min`
  - `hm_five_no_odd_order_root`
  - `padicValRat_five_harmonic_pos_imp`, `harmonic_odd_padicValRat_five_le_zero`, `one_add_harmonic_mul_five_pow_val_le`
- **Python verification (`Yamamura/Research/check_five_seven_adic.py`):** Independently matches exact rational discriminants for $p = 5, 7$, verifies $J_3, J_5, J_7$, verifies $1 + H_{7d} \bmod 7$, and tests the $m = 2$ band on odd squares $s^2 \le 40401$.

## Next formalization and research obligations

1. **Formalization:** Connect `truncatedLog_comp_one_add`, `binomial_taylor_val_strict_min`, `hm_five_no_odd_order_root`, and `one_add_harmonic_mul_five_pow_val_le` to the $5$-adic valuation of $\operatorname{disc}(F_n)$ over $\mathbb{Q}_5(\zeta_n)$, and formalize the published Galois containment $\operatorname{Gal}(F_n) \supseteq A_n$.
2. **Mathematical frontier:** As shown in `research/failures/three-five-adic-square-obstruction.md`, neither $p = 3$ nor $p = 5$ can witness any odd square degree. Proving Yamamura's conjecture unconditionally for all odd squares $n = s^2$ in the third dyadic quarter $(\frac{3}{2} 2^k, \frac{7}{4} 2^k)$ remains the central open obstruction; the $m = 2$ degree-dependent witness $\left(\frac{(2^n+1)/3}{p}\right)$ for $p \in (n/3, n/2]$ is a promising target for further analytic study, though its exponential conductor $\sim 2^n$ resists standard GRH character-sum bounds.
