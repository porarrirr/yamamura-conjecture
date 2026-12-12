# Unit probes have a rank ceiling at inverse orbits; a real valuation-one probe passes it

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7655993602). This treats the inverse-Frobenius sector which the cyclotomic-unit projection in #821 removes. Related to the two Hasse signs of #693, inverse-content analysis #792/#809, and the disjoint-support parity probe of #826. The actual harmonic coefficients and target are unchanged.

## 1. Every conjugation-symmetric principal probe, not just cyclotomic units

Let $d>1$ be odd, $K=\mathbb Q(z)$ with $z=\zeta_d$, $L=K^+$, and let $c$ denote conjugation. Consider $\alpha\in K^\times$ with $c$-invariant principal fractional ideal. Then $\alpha/c(\alpha)$ is an algebraic unit whose complex conjugates all have absolute value 1. By Kronecker it is a root of unity, so it is $\epsilon z^j$ with $\epsilon\in\{1,-1\}$ (the roots of unity in this odd cyclotomic field are $\mu_{2d}$). Multiplying $\alpha$ by a suitable power of $z$ makes it real if $\epsilon=1$ and anti-real if $\epsilon=-1$. This multiplier is a square since $d$ is odd. The sign $\epsilon$ is global, independent of the prime being probed.

At odd $p\nmid d$ with inversion in its residue Frobenius group, put $Q=p^{f/2}$ for $f=\operatorname{ord}_d(p)$. Let $e=v_{\mathfrak P}(\alpha)$ and reduce $p^{-e}\alpha$ at $\mathfrak P\mid p$. In the real case its character in $\mathbb F_{Q^2}$ is positive because it lies in $\mathbb F_Q^\times$, after the same harmless monomial. In the anti-real case the adjusted unit $u$ satisfies $u^{Q-1}=-1$, so its character is
$$
 \kappa_p=(-1)^{(Q+1)/2}.
$$
In particular **arbitrary symmetric principal probes that are units at the stationary primes yield at most one bit per conductor on the entire inverse sector**, namely the bit obtained from $1-z$, which becomes anti-real after its odd-order monomial correction. At primes with $Q\equiv3\bmod4$, even this bit is identically zero. For an individual stationary contact of depth $a$ and angular unit $v$, a probe allowed to overlap with it has tame Hilbert symbol
$$
  (p^a v,\alpha)_{\mathfrak P}
     = \chi_{\mathfrak P}(\bar v)^e
          \kappa_p^{a\, [\epsilon=-1]},
$$
since the residue field is a square field and the $(-1)^{ae}$ factor has trivial character there. Thus **a nonzero probe valuation can recover an angular unit that every unit probe misses**.

The global unit specialization is exact:

* If $d=q^j$ is an odd prime power, reduction at the unique prime above $q$ sends $z$ to 1 and conjugation to the identity on the residue field. It kills the negative option for any global unit. More generally, for a conjugation-symmetric fractional ideal, dividing $\alpha$ by $(1-z)^{v_q^{K}(\alpha)}$ makes this argument apply; the negative option is precisely odd exponent of the prime above $q$.
* If $d$ has at least two distinct prime factors, $1-z$ is itself a unit, because $\Phi_d(1)=1$. Its adjusted sign is negative, so the upper bound of one attainable bit is exact whenever $\kappa_p=-1$. All other unit words there have the same component or zero.

For the two harmonic trace forms with square local determinant, the ratio is the product of the $(1-z)$ characters on the odd-depth parts. Consequently adding more global unit probes, circular or otherwise, cannot extract another row from inverse sites distinct from those old ratio contributions. This is a limitation on one strategy, not on global probes with nontrivial valuations.

### Exact folding at split real places as well

There is a complementary statement at all odd tame primes, including mixed involutions (even Frobenius order without inversion). Let $B=N_{K/L}(A)$ as below. Every symmetric principal probe can be written, modulo an odd-order monomial square, as
$$
 u=(1-z)^\delta w,\qquad w\in L^\times,\quad\delta\in\{0,1\}.
$$
Indeed the corrected sign of $1-z$ is anti-real, so dividing by it in the anti-real case leaves a real probe. If $u$ is a unit at $p\nmid d$, then so is $w$. At each rational odd tame $p$ one has
$$
 \prod_{P\mid p}(A,u)_P
  =\left(\prod_{Q\mid p}(B,w)_Q\right)
      \left(\prod_{P\mid p}(A,1-z)_P\right)^\delta .
$$
For a split real place this follows by multiplying the symbols of the two conjugate places with the same real probe. At an inverse real place the $w$ character is trivial and $B$ has even depth, so both real-probe expressions are positive. This proves the identity here without any global assumptions on $A$.

In particular **every such unit-probe equation at every tame prime uses only the odd-depth profile of the real norm plus the one absolute twist**. At a split real place the real profile retains only the sum of the two conjugate depths modulo two, never their individual values; it forgets the matched odd/odd pairs. If additionally $\chi_{\mathbb F_{p^f}}(-1)=+1$, the $1-z$ characters on the two conjugate places agree, so the absolute twist does not detect those matched odd/odd pairs either. When that character is $-1$, a matched odd pair contributes $-1$ only through the absolute twist column. Mixed involutions have even $f$ and therefore fall in the first case. This identifies exactly what enlarging the probe list within symmetric locally-unit ideals cannot add even **away** from the inverse primes. It does not constrain probes whose own valuation overlaps a harmonic contact, such as the real transport below.

## 2. Constructive real transport of the angular unit

Put $y=z+z^{-1}$ and $B=N_{K/L}(A(z))$ where $A=L_n F_n$. In fact the following works for any $A(z)\ne0$. Assume that at one inverse site $P$ of $L$ above an odd $p\nmid d$, the leading unit of $B$ is nonsquare. Its valuation is even, because the residue extension $K/L$ there is unramified quadratic. If a contact weight upstairs is $p^a v$, the relevant residue is $N(\bar v)$, so it remembers the angular unit, not just $a\bmod2$.

Let $m=f/2$, the degree of the real residue field at $P$. Given any finite set $S$ of rational primes, enlarge it by $p$, $2$, every prime dividing $d$, and every prime where $B$ is not a unit. Choose a monic $g(Y)\in\mathbb Z[Y]$ of degree $m$ as follows.

1. Modulo $p$, choose the exact minimal polynomial of $y\bmod P$. This vanishes at $P$ and no other real prime above $p$: $p\nmid d$, and the real residue roots, indexed by primitive roots modulo inversion, are distinct. Adjusting the constant coefficient by a multiple of $p$ realizes valuation exactly 1 at $P$, as at most one of the $p$ choices vanishes modulo $P^2$.
2. At all other odd primes in $S$ prescribe $g(Y)\equiv Y^m$, and at 2 prescribe this modulo 8. The coefficient CRT gives both prescriptions simultaneously. The algebraic integer $y=z^{-1}(1+z^2)$ is a unit, by $\Phi_d(-1)=\Phi_{2d}(1)=1$ for odd $d>1$.

Use the real probe $\rho=g(y)/y^m$. The symbol $(B,\rho)_P$ is negative. At the other primes over the selected rational $p$, the probe is a unit and all valuations of $B$ are even; the symbols are positive. At other odd primes in $S$ the probe is a square unit, and at 2 it is $1$ modulo 8 and thus square. At real places $B>0$. By Hilbert reciprocity there is some $Q$ above $\ell\notin S$ where $\rho$ has odd valuation and $B$ is a nonsquare unit. Since $g$ is monic of degree $m$, the residue degree of this real prime is at most $m$: $\bar y$ is a root of the nonzero reduction of $g$ there and generates the real residue field. Equivalently $\ell^k\equiv\pm1\bmod d$ for some $1\le k\le m$. Thus one forces degree-controlled external nonsquare units at arbitrarily large primes, without a density or prime-distribution argument. For a quadratic inverse orbit the forced rational prime satisfies $\ell\equiv\pm1\bmod d$.

This differs from the disjoint-support construction in #826: the probe deliberately has valuation one at the **even-depth norm** $B$ at $P$, recovering a leading-unit character. A dual nonsquare unit in one real place is not automatically a nonsquare of the *full* rational discriminant.

## 3. Actual fixed-coefficient example and full independent check

At the strict-Q3 degree $n=5^{142}$ and prime $p=19$, the known inverse contact of #809 is the **only** stationary factor, $J=X^2+15X+1$ of order 5. The normalized leading digits are $(6,3)$ (exponent 77). The actual depth is one in its quadratic field with angle $17X+3$ for the chosen lift. Its norm is 8; the regular norm is 2; the full normalized unit is 16. Thus the determinant is locally square. For the odd-depth two-dimensional block, the trace discriminant bit and the $-1$ factor cancel, leaving $\chi_{19}(8)=-1$ as the first Hasse sign. The twist has norm $J(1)=17$, a square. Therefore the actual pair is **$(-,-)$**, invisible to every conjugation-symmetric probe which is a unit at this inverse prime, even to $1-z$.

A concrete real companion test uses $\rho=(4602-y)/(2-y)$ in $\mathbb Q(\sqrt5)$, where $y^2+y-1=0$. Its norm is
$$
 \frac{4602^2+4602-1}{5}=19\cdot222979.
$$
It has simple support at the real place $y=4\bmod19$ and at the real place $y=4602\bmod222979$, both inverse primes for the conductor 5. At the second, $B$ has normalized residue 35074, a nonsquare. More importantly the checker independently verifies at 222979 that the **entire** stationary gcd is 1 and the **full** normalized discriminant unit is 198830, a nonsquare. So 222979 truly witnesses nonsquareness for this degree, not just a packet-level angular bit. This last step is verified separately and no generic local-to-full transfer is claimed.

### Exact refutation of automatic transport to the full determinant

At the **same** stationary anchor, take the equally valid real probe with $t=10302$. Its norm is $19\cdot1117279$, and 1117279 is prime and inverse for conductor 5. The selected real place has normalized $B$-unit $851958$, a nonsquare, and the entire stationary gcd is again 1. Nonetheless its full normalized discriminant unit is $961755$, a square. Thus even a linear probe with a single external rational prime, an actual angular nonsquare, and **no stationary contact at all** there does not suffice to infer a rational nonsquare.

The packet checks explain the difference: at 222979 both real order-5 place units (35074 and 29877) are nonsquares, so conductor 5 itself is square, but 65 of the 142 rational conductor units are nonsquares in total. At 1117279 the other real order-5 unit (212996) is square, so conductor 5 itself is nonsquare, but the other packets contribute another odd number of nonsquare factors: the total count is 70. These parity counts are checked by descending the exact resultant across each successive power of 5.

Both outcomes persist together in infinitely many strict-Q3 powers $5^E$, $E$ even. The three local computations fix four open logarithmic windows (base 2, the first two digits in base 19, and the first digit in bases 222979 and 1117279). For each fixed leading harmonic polynomial, take a finite period of $X$ on the nonzero-root part of $(X-1)JH_b$ over the residue field, for example $p$ times the lcm of $p^j-1$ over its irreducible degrees $j$. Its 5-part is saturated by $E=142$: $v_5(p^2-1)=1$ at all three primes and $j\le966$, so $v_5(p^j-1)\le5$. An arithmetic progression through 142 fixes all three modular powers, and simultaneous compact-torus returns preserve the open digit conditions. The full unit classes and the two real probe outcomes are therefore stable on an unbounded subsequence, not only at one numerical example.

Replay Yamamura/Research/check_inverse_angular_unit_ceiling.py with python-flint. It checks the three actual sites, the complete packet parities at both dual primes, and 128 inverse residue-field controls. The Lean kernel checks the real/anti-real Euler algebra and exact sign arithmetic, not the number-field classification, Hilbert reciprocity or harmonic lift. First missing step: make the real-probe angular transport yield a full rational nonsquare or a global contradiction for every prescribed degree; the prime-square obstruction is not settled.
