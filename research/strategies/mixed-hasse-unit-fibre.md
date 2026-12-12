# Transport an unequal mixed Hasse pair to the upper unit word

Research for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7655696099). Relates the actual local signs in [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693) to the cyclotomic-unit reciprocity words of #804/#821. Unlike #708, the relative norm below is applied to the units, not the harmonic-value self pairings. No target, route, graph or verifier changes.

## One odd orbit in each adjacent conductor

Let $n$ be an odd square, $p\nmid n$ odd, and suppose $\operatorname{disc}(F_n)$ is square in $\mathbb Q_p$. Suppose the only odd-depth unramified stationary orbits are represented by $\alpha,\beta$ of orders $q^j,q^{j+1}$ for an odd prime $q$ and $j\ge1$. All other orbits may have arbitrary **even** depth. The Hasse ratio of the two trace forms is
$$
 \frac{\epsilon_p(V)}{\epsilon_p(U)}
 =
 \chi_{\alpha}(1-\alpha)\chi_{\beta}(1-\beta)
$$
by the tame trace formula of #693, where each character is in the corresponding residue field. This formula uses the invertibility of $1-z$ on the unramified nonidentity roots and the square determinant hypothesis.

Choose compatible embeddings in the algebraic closure of $\mathbb F_p$ and a unit $a\bmod q^j$ such that $(\beta^q)^a=\alpha$. Use a lift of $a$ and $U_b(z)=(1-z^b)/(1-z)$. Multiplying all $q$ relative conjugates over the fibre gives
$$
 \prod_{k=0}^{q-1} U_{a+kq^j}(\beta)
      =\frac{1-(\beta^q)^a}{(1-\beta)^q}
      =\frac{1-\alpha}{(1-\beta)^q}.
$$
Indeed $\beta^{q^j}$ runs through the primitive $q$-torsion group on these exponents. The ratio of residue degrees
$\operatorname{ord}_{q^{j+1}}(p)/\operatorname{ord}_{q^j}(p)$
is either 1 or $q$, hence odd. Thus the upper field character of $1-\alpha$ is its original lower field character. The upper **averaged unit bit** on this fibre is exactly the bit of the old Hasse ratio. If the two Hasse signs differ, at least one upper word entry in the fibre is negative. If the relative degree is $q$, the $q$ exponents are conjugate under Frobenius and their entries are equal, so every entry in the fibre is negative. The argument needs neither of the two individual absolute signs, nor separate assumptions about the angular units.

More generally, let there be several odd orbits in the two packets but none outside them. If one multiplier $a$ matches the $q$-powers of the upper odd orbits with the lower odd orbits bijectively (after choosing compatible embeddings), multiplying the same identities shows that the fibre sum in the **upper** word equals the Hasse-ratio bit. The matching assumption is important; just knowing the numbers of orbits agree does not identify their twists.

For actual strict-Q3 $n=q^{2e}$, the ordinary upper cyclotomic-unit word sums to zero over all rational tame places of the packet: dyadic inversion cancels it, and above $q$ the harmonic value $L_nF_n$ is a unit because $q^{2e}F_n\equiv X^n\bmod q$. So a nonzero raw fibre bit forces another upper contributor. If, in addition, the primitive odd-character projection is nonzero, #821 removes nonsplit contributors. These are alternatives to a proof of local impossibility: they relate distinct primes. They do not by themselves show that a forced prime is outside the collision set.

## An aggregate equation without any orbit matching

There is a stronger replacement in the odd-Frobenius sector for $q\equiv3\bmod4$, $q\ge7$. Take actual $n=q^{2e}$ and an odd prime $p\ne q$ with $f=\operatorname{ord}_q(p)$ odd. The residue degrees of all conductor packets $d=q^j$ are odd multiples of $f$. Let $H_d$ be the square subgroup of $(\mathbb Z/d)^\times$; its order is odd. For each depth-odd orbit $\gamma$ in conductor $q^j$, its lower projection is $\gamma^{q^{j-1}}$. Choose any primitive $q$-th root $\zeta$ and label $\gamma$ by the square/nonsquare status of the unique $u\bmod q$ such that $\gamma^{q^{j-1}}=\zeta^u$. The label is unchanged by residue Frobenius because that subgroup is odd. Let $L_p$ count the negatively labelled odd-depth orbits modulo two.

Write $\omega_p$ for the XOR, over packets and $a\in H_d$, of their local unit word bits. If the full local discriminant is a square, and $b_p$ is the Hasse-ratio bit, then
$$
  b_p=\omega_p+\operatorname{bit}_p(-1)\,L_p.
$$
Indeed the relative product of $1-\gamma^a$ for $a\in H_d$ is $V(\gamma^{q^{j-1}})$ where $V(z)=\prod_{h\in H_q}(1-z^h)$. Inversion sends $V(\zeta)$ to $-V(\zeta)$: the count $|H_q|=(q-1)/2$ is odd and the sum of its exponents is zero modulo $q$ for $q\ge7$. As $V(\zeta)V(\zeta^{-1})=q$, its square is $-q$. The product for $\gamma$ is therefore $(-1)^{L(\gamma)}V(\zeta)$. This common reference lies in $\mathbb F_p$ since Frobenius is in $H_q$, and every residue extension has odd degree. The determinant-square hypothesis gives an even number of odd orbits (each has odd dimension), cancelling the common reference bit. The denominators of $U_a$ have odd exponent, so give exactly the Hasse-ratio bit. This also shows independence from the choice of $\zeta$.

In particular at any $p\equiv1\bmod4$ in this sector, unequal Hasse signs give a nonzero packet unit word **without** a matching hypothesis or any bound on the number of contacts. The extra term at $p\equiv3\bmod4$, and even residue degrees, cannot simply be discarded in a global argument. The checker tests this identity for every lower/upper pair in split fields at two primes of opposite residue classes modulo 4.

### Global consequence in the pure odd-power tower

For $n=q^{2e}$ under a global square assumption, the two old products imply the following equivalent ratio condition in this sector:
$$
 1=\sum_{\substack{p\ne q\ {\rm odd}\\
              \operatorname{ord}_q(p)\ {\rm odd},\ p\equiv3\bmod4}}L_p
   +\sum_{\substack{p\ne q\ {\rm odd}\\
              \operatorname{ord}_q(p)\ {\rm even},\ p\equiv1\bmod4}}E_p
   \quad\text{in }\mathbb F_2 ,
$$
where $E_p$ counts odd-depth orbits modulo two. For even residue degrees the unit words vanish: inversion is a Frobenius power and the corrected unit is a square. Now $V(\zeta)^2=-q$ and $\left(\frac{-q}{p}\right)=\left(\frac pq\right)=-1$; the quadratic residue norm of $V(\zeta)$ is $q$. Because the residue degrees have exactly one factor two, the character of $V(\zeta)$ in each residue field is $\left(\frac qp\right)=-\left(\frac{-1}p\right)$. The odd-size half product therefore gives the stated contribution $E_p$ precisely when $p\equiv1\bmod4$.

At $p=q$, the normalized harmonic value is 1 modulo every maximal ideal, hence a square; the odd-prime Hasse ratio is trivial there. In detail, the unweighted trace form on the nonidentity summand of $\mathbb Q_q[X]/(X^n-1)$ is hyperbolic: in the full cyclic basis it is a line of coefficient $n$ and inverse-pair hyperbolic planes, and the removed identity factor is a line of coefficient 1, isometric to that line since $n$ is square. The twist by $1-z$ is also hyperbolic, since after multiplying its coefficient by the square $z^{-1/2}$ it is anti-invariant under inversion; on each quadratic extension of the fixed ring its trace is a cross term only. Scaling does not affect hyperbolicity. Finally the odd-place packetwise unit products sum to zero, and the original two global odd-place signs have ratio $-1$ by #693. This recovers a quadratic-label form of the ratio condition (compare #807/#809), not a proof of incompatibility with the exact signs.

## Actual mixed fixed-coefficient site

At strict-Q3 $n=13^{116492}$ and $p=677$, the leading digits are $(649,418)$ with normalization exponent 45843. The only contacts are $\alpha=533$ of order 13 and $\beta=90$ of order 169, both split and depth one. The monic gcd with $X^{13^4}-1$ is exactly their product; higher orders have residue degrees at least $13^3>649$. The exact normalized angular units are 504 and 309 with regular norm 179 and total unit 592, a square. The odd-depth part here consists of two split lines at depth one. The first sign is the character of $-504\cdot309$, negative; the twist has negative character at $(1-533)(1-90)$, so the actual pair is $(-,+)$. The independent no-contact unit 12 at 17 is nonsquare, so the degree is not a counterexample.

At this site $\beta^{13\cdot5}=\alpha$. The exact thirteen unit bits in its fibre are
$$
 (0,1,1,1,0,0,1,1,1,1,0,0,0);
$$
their sum is one. The primitive order-39 projection in the upper packet is also nonzero: use $S=(1,99)$ and the odd part generated by $2^4$ modulo 169. Therefore another completely split upper odd-depth contributor exists, though it is not located or proved isolated. The local pattern and the outside witness at 17 persist on infinitely many strict-Q3 powers of 13 by keeping the verified residue periods fixed on a progression of even exponents and making simultaneous logarithmic returns in bases 2, 677 and 17. At the split contacts no Frobenius orientation term is needed.

## Reproduction

Run Yamamura/Research/check_mixed_hasse_unit_fibre.py with python-flint. It verifies the exact harmonic gcd, precision-two digits, regular resultant, relative product, upper primitive projection and outside unit. Lean checks the parity-forcing implication and exact fibre and Hasse arithmetic, not the number-field trace transfer, recurrence or Hilbert reciprocity. Universal matching or isolation of the forced upper contributor remains open.
