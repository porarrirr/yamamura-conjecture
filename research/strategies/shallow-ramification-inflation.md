# Shallow ramification inflation of the local discriminant class

Refs #1, #512, #568, #628. This transports actual whole squareclasses uniformly through ramification rather than imposing a fixed ramification height. It does not produce a prime for every prescribed degree.

## Transfer theorem

Let $p$ be odd and $m$ odd with $p\nmid m$, $k\ge1$, and $N=mp^k$. Set $S_m(X)=F_m(X)-1$. Assume $v_p(S_m(\alpha))\le0$ at every $m$-th root of unity $\alpha$, including $1$, in the unramified extension containing those roots. Then
$$
 [\operatorname{disc}(F_N)] =
 \left[(-1)^{(N-1)/2}mp^k\prod_{\alpha^m=1,\ \alpha\ne1}S_m(\alpha)\right]
 \quad\text{in }\mathbb Q_p^\times/\mathbb Q_p^{\times2}.
$$
In particular, if $v_p(F_m(\alpha))<0$ at every nontrivial $\alpha$ and $v_p(S_m(1))\le0$, then
$$
 [\operatorname{disc}(F_N)]
 = [(-1)^{(N-m)/2}p^k\operatorname{disc}(F_m)] .
$$
Thus even powers of $p$ preserve the **whole** local squareclass, including any nonsquare unit when the valuation is even. Under the stronger hypotheses the valuation itself is
$$
   v_p(\operatorname{disc}(F_N))
 = -k(N-2)+p^k v_p(\operatorname{disc}(F_m))
   +(p^k-1)v_p(S_m(1)).
$$

**Proof.** Every $N$-th root factors uniquely as $\alpha\beta$ with $\alpha^m=1$, $\beta^{p^k}=1$. Splitting denominators according to divisibility by $p^k$ gives the exact identity
$$
 p^k F_N(\alpha\beta)
   = S_m(\alpha^{p^k}) + p^k
     + \sum_{1\le j\le N,\ p^k\nmid j}(p^k/j)(\alpha\beta)^j.
$$
The last two terms are in $p\mathcal O$ in the cyclotomic local extension. Divide by $S_m(\alpha^{p^k})$: each ratio is in $1+p\mathcal O$ because the denominator has nonpositive valuation. The product of all ratios over $\alpha\beta\ne1$ is Galois invariant, hence belongs to $1+p\mathbb Z_p$ and is a square. The center value $S_m(1)$ occurs $p^k-1$ times (even), while the product over all other centers occurs $p^k$ times (odd); raising $\alpha$ to $p^k$ only permutes the tame roots. Insert this into $\operatorname{disc}(F_N)=(-1)^{(N-1)/2}N\prod_{\zeta\ne1}F_N(\zeta)$; the scale $p^{-k(N-1)}$ is a square. Under strict negativity at the nontrivial centers, $S_m(\alpha)/F_m(\alpha)\equiv1$ in the residue field; its Galois-invariant product is again a principal unit and a square. Accounting for valuations before passing to classes gives the stated exact valuation. The even-$k$ sign is trivial since $p^k\equiv1\bmod4$.

The hypotheses cannot simply be discarded. At $p=5$, the exact discriminants for $m=3$ and $mp^2=75$ both have even valuation but opposite unit characters. Here $F_3$ at the nontrivial tame roots is a unit, and its replacement by $S_3$ changes the squareclass. In fact the weaker formula still applies and gives the correct square at 75.

## Actual two-parameter strict-Q3 witnesses

For $p=11$ take $m=s^2$, $s\equiv117\bmod1320$, and
$$
  1244\cdot11^{e-2}\ \le m <\ 1245\cdot11^{e-2},\qquad e\ge2.
$$
These bounds imply $\lfloor m/11^{e-1}\rfloor=113$ and $\lfloor m/11^e\rfloor=10$. By the maximal-digit calculation of #628, the singular normalized tame gcd is exactly $\Phi_3$, with both valuations one after normalization by $11^e$. The other tame roots are depth zero. Thus $v_{11}(F_m(\alpha))<0$ for every $\alpha\ne1$. For the pure center, reducing $11^e S_m(1)$ modulo $11^3$ retains exactly the terms indexed by multiples of $11^{e-2}$. Reindexing by this number gives the finite sum $11^2\sum_{j=1}^{1244}1/j\bmod11^3=847=7\cdot11^2$ (each term is 11-integral). This proves $v_{11}(S_m(1))=2-e\le0$, independently of a harmonic-tree exhaustion.

Hence every $n=m11^{2h}$, $h\ge0$, has the nonsquare angular class of $8\bmod 11$ and even discriminant valuation. For any fixed $h$, density of fractional parts of $(e+2h-2)\log_2 11+\log_2 1244$ puts the entire degree interval strictly inside Q3 infinitely often: the allowed scaled lower endpoints have interior $(3/2,(7/4)(1244/1245))$. In those epochs the interval for $s$ grows without bound, so eventually contains the indicated progression. Also for each fixed admissible $m$, infinitely many heights $h$ themselves hit strict Q3 by density of the rotation by $2\log_2 11$. In particular this shows infinitely many strict-Q3 witnesses **at each prescribed even 11-ramification height** rather than just unramified witnesses. The fixed $m$ seeds at 97 and 137 from #628 also pass the center test (their normalized valuations at the center are one) and yield two more infinite ramified towers.

## Verification and next obstacle

Python runs 12 exact full rational resultant comparisons at bounded $m,mp^2$ and independently checks the $p=5$ failure if the stronger hypothesis is removed. For the $m=13689$ seed it explicitly reduces the original normalized polynomial modulo the ten mixed cyclotomic factors for $0\le k\le3$ (including the tame level in each run), and separately checks the pure factors. It tests 46 strict-Q3 cells in the two-parameter cylinder and finds 44/40/44 strict-Q3 heights among the first 200 in the three fixed towers. Only the proofs above give the unbounded conclusions. Lean verifies the square-cancellation algebra and seed arithmetic; the p-adic transfer and irrational-rotation link are written proofs.

```sh
python3 Yamamura/Research/check_shallow_ramification_inflation.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The first unresolved obligation remains a degree-adaptive choice of prime. For this route a concrete question is whether deeper tame centers can be replaced by a uniform, computable correction when $v_p(S_m(alpha))ge1$.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.ShallowRamificationInflation` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.ShallowRamificationInflation` compiles under Lean 4.36 and is kernel-checked: the square-cancellation inflated product algebra, nonsquareness of 8 mod 11, and exact seed arithmetic behind wild ramification transfer. Registered as graph node `shallow-ramification-inflation-input`. The p-adic valuation and rotation arguments remain unformalized.
