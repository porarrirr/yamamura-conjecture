# All-depth archimedean bound for the large relative-lift sector

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7554407277)),
[#253](https://github.com/porarrirr/yamamura-conjecture/pull/253),
[#254](https://github.com/porarrirr/yamamura-conjecture/pull/254),
[#430](https://github.com/porarrirr/yamamura-conjecture/pull/430),
[#449](https://github.com/porarrirr/yamamura-conjecture/pull/449) and
[#451](https://github.com/porarrirr/yamamura-conjecture/pull/451).
Mathematical research; target/exploration. This bounds actual mass *at all
valuation depths*, rather than improving the capacity of a first layer.
It does not imply an odd valuation.

## 1. One short row majorizes all deep relative fibres

Let \(n>1\) be odd, \(d>1\) divide \(n\), \(L=\operatorname{lcm}(1,\ldots,n)\),
\(F_n=1+\sum_{k=1}^n X^k/k\), and \(A_d=L F_n(\zeta_d)\).
Let \(p\nmid n\) be prime. Write
\[
 b=\operatorname{ord}_{\operatorname{rad}(d)}(p),\qquad
 g=\gcd(d,p^b-1),\qquad J=d/g.
\]
Suppose \(J>1\), and put \(m=n/J\), \(K=\mathbf Q(\zeta_d)\),
\(K_0=\mathbf Q(\alpha)\), \(\alpha=\zeta_d^J\). Here
\(\operatorname{rad}(g)=\operatorname{rad}(d)\), so \(g>1\), \(g\mid m\)
and \([K:K_0]=J\). The order of \(p^b\) modulo \(d\) is exactly \(J\)
by LTE separately at each odd prime dividing \(d\). It therefore
generates \(\operatorname{Gal}(K/K_0)\), as it acts trivially on \(\alpha\).
Thus at \(p\) the relative prime extension is unramified and inert:
each prime \(\mathfrak q\) of \(K_0\) above \(p\) has a unique
\(\mathfrak P\) above it, with \(f_{\mathfrak P}=J f_{\mathfrak q}\).
The statement also holds if any \(J>1\) dividing the full relative
defect is used and \(g=d/J\).

The first nonconstant row, in the expansion in powers of \(\zeta_d\)
over \(K_0\), is
\[
   B_{d,J}=C_{n,J}\sum_{j=0}^{m-1}\frac{\alpha^j}{1+Jj},\qquad
   C_{n,J}=\operatorname{lcm}_{0\le j<m}(1+Jj) .
\]
Indeed the relative trace of \(\zeta_d^{-1} A_d\) is
\(J L\sum_j \alpha^j/(1+Jj)\), by the geometric sum over the \(J\)-th
roots of unity. Since the relative automorphisms fix \(\mathfrak P\),
the trace cannot lower the normalized \(\mathfrak P\)-valuation of
\(A_d\). Write \(a_{\mathfrak P}=v_{\mathfrak P}(A_d)\),
and \(e_p=v_p(L)\) (zero if \(p>n\)). Integrality of \(B_{d,J}\) and
\(p\nmid J\) give
\[
 v_{\mathfrak q}(B_{d,J})\ \ge\ (a_{\mathfrak P}-e_p)_+ .
\]
No cancellation hypothesis is needed. After multiplying by residue degrees,
and summing over all \(p\nmid n\) with this particular defect \(J\), obtain
\[
 \sum_{p:\,J(d,p)=J}\log p\sum_{\mathfrak P\mid p}
          f_{\mathfrak P}(a_{\mathfrak P}-e_p)_+
       \ \le\ J\log |N_{K_0/\mathbf Q}(B_{d,J})| .          \tag{1}
\]
Terms in this and all subsequent sums over \(p\) mean \(p\nmid n\).
At \(p>n\) the left includes **the entire actual depth**, not just the
first valuation layer. The descent itself is #254; (1) uses just one row
and bounds its global archimedean size below.

## 2. Nonzero row and the short arithmetic-progression denominator

For any conjugate \(z\) of \(\alpha\), \(z^m=1,z\ne1\), write
\(a_j=1/(1+Jj)\). Abel summation gives
\[
 (1-z)\sum_{j=0}^{m-1} a_jz^j
     =\sum_{j=0}^{m-2}(a_j-a_{j+1})(1-z^{j+1}).
\]
The real part on the right is strictly positive: each summand is
nonnegative, and the first is positive since \(|z|=1,z\ne1\).
In particular the norm in (1) is a nonzero integer.

To bound \(C_{n,J}\), let \(P_0=\prod_{j<m}(1+Jj)\).
For \(p\nmid J\) and \(p^k\le m\), at least
\(\lfloor m/p^k\rfloor\) entries of the row are divisible by \(p^k\).
After subtracting the contribution of the maximum prime power in
\(C_{n,J}\), at least \(\lfloor m/p^k\rfloor-1\) remain at this level.
Consequently, with \(\psi(m)=\log\operatorname{lcm}(1,\ldots,m)\),
\[
 \log C_{n,J}\le m\log n-\log(m!)+\psi(m)
                            +\sum_{p\mid J}v_p(m!)\log p .
\]
(The same bound follows from
\(m!\mid(P_0/C_{n,J})\operatorname{lcm}(1,\ldots,m)\prod_{p\mid J}p^{v_p(m!)}\).)
The factorial integral bound, Chebyshev's \(\psi(m)=O(m)\), and
\(\sum_{p\mid J} v_p(m!)\log p\le m\sum_{p\mid J}\log p/(p-1)\le m\log J\)
imply \(\log C_{n,J}=O(m(1+\log J))\), uniformly.
Also \(\sum_{j<m}|a_j|\le m\). Thus (1) is at most
\[
                   O\bigl(n\varphi(d)(1+\log J)/J\bigr).   \tag{2}
\]
Here \(J\varphi(g)=\varphi(d)\) and the implicit constant is absolute.
The coefficient-row support theorem alone does not give (2).

## 3. Uniformly negligible large-defect mass

Use the high block \(\mathcal B=\{d\mid n:d>1,n/d<Y\}\) of #449, where
\(Y=\exp(3H\log H)\) and \(H=\log\log n\). Its actual prime-to-degree
unpaired product is \(X\); the unmatched surplus is \(U=X/\gcd(X,Z)\).
Unpairing and eliminating lower overlap only decrease the original depths.
Summing (2) over \(J>T\) and \(d\in\mathcal B\) bounds the normalized
excess part by
\[
              O\left(n^2\sum_{J\mid n,\ J>T}(1+\log J)/J\right),
\]
using \(\sum_{d\mid n}\varphi(d)=n\).
To restore full depths at \(p\le n\), the extra mass is at most
\(\sum_{p\le n} e_p\log p\,\kappa^{\rm raw}_p\), where the raw first-layer
degree \(\kappa^{\rm raw}_p\le n/p\) by #451's leading-band argument
*before* unpairing. Since \(e_p\log p\le\log n\) and
\(\sum_{p\le n}1/p=O(\log\log n)\), this is
\(O(n\log n\log\log n)\). In particular there is no small-prime depth
exception to the mass estimate.

Take \(T=\exp(20H\log H)\) for sufficiently large \(n\).
For \(\eta=1/H\), the finite divisor moment is
\[
 \sum_{J\mid n} J^{-1+\eta}
   \le \prod_{p\mid n}(1-p^{-1+\eta})^{-1}=O(H^{2e}).
\]
For \(p\le\log n\) use \(p^\eta\le e\) and
\(\sum_{p\le\log n}1/p\le\log H+O(1)\) (Mertens).
For the remaining primes each \(p^{-1+\eta}\le e/\log n\), and there are
at most \(\log n/H\) of them. Since \(n\) is odd and \(H\ge2\),
\(-\log(1-x)\le2x\) for all the factors here once \(H\) is sufficiently
large. Finally \((1+\log J)J^{-\eta/2}=O(H)\) and
\(T^{-\eta/2}=H^{-10}\), so the tail is \(O(H^{1+2e-10})\). In particular
it is \(o(1/H)\). By the standard \(n/\varphi(n)=O(H)\) bound used in
#451, the **total** raw high-block logarithmic contribution from all
\((d,p)\) with \(J(d,p)>T\) is
\[
                              o(n\varphi(n)).              \tag{3}
\]
This holds pointwise, with an absolute error, for all odd \(n\) tending
to infinity. It does not need a conjectural bound for the maximum depth.

## 4. Whole prime sectors and the improved size cutoff

Define \(\lambda=\operatorname{lcm}_{\ell\mid n}(\ell-1)\)
and the effective modulus
\[
     Q(n)=\prod_{\ell^a\parallel n}\ell^{(a-1-v_\ell(\lambda))_+}.
\]
For a divisor \(M\mid n\) use \(Q(M;n)\) for the same formula on \(M\),
keeping the same \(\lambda\). If a high-block column has \(J\le T\), then
\(M=d/J>n/(YT)\) and \(p^\lambda=1\pmod M\), since
\(b\mid\lambda\). Let **good** primes be those \(p\nmid n\) with
\(p^\lambda=1\) modulo *some* such divisor \(M\). At every other prime
all contributing high-block columns have large defect. From (3),
\[
      \log U_{\mathrm{bad}}=o(n\varphi(n)),\qquad
      \log U_{\mathrm{good}}\ge (1/\pi^2-o(1))n\varphi(n)
                                                               \tag{4}
\]
by #449 for odd squares. The prime-power constant improves to \(1/8\).
This deletes entire rational primes, not subsets of their coordinates:
if \(U\) is a square, \(U_{\mathrm{good}}\) is still a square.

The cyclic unit group at \(\ell^a\parallel M\) has exactly
\((\ell-1)\ell^{\min(a-1,v_\ell(\lambda))}\) choices, so the fraction of
permitted residues modulo \(M\) is at most \(1/Q(M;n)\).
Since \(Q(M;n)\ge Q(n) M/n\), that fraction is at most
\(YT/Q(n)\). For \(P\ge n\ge M\), the number of candidate integers
up to \(P\) is at most \(2P\,YT/Q(n)\) per \(M\). With #451's raw
support and #430's \(O(n^{2/3})\) geometric bound, this gives
\[
   S_{\mathrm{good}}(P)
      = O\left(n\log n+n^{2/3}P\log P\,
                      \min\{1/\log P,\tau(n)YT/Q(n)\}\right)      \tag{5}
\]
where the first term in the minimum uses Chebyshev exactly as in #451.
All losses \(\tau(n)YT\) are \(n^{o(1)}\), independently of the integer.
For fixed \(0<\epsilon<1/3\) take
\[
       P=n^{4/3-\epsilon}Q(n),\qquad D=\lfloor n^{\epsilon/2}\rfloor .
\]
Equation (5) gives \(D S_{\mathrm{good}}(P)=o(n\varphi(n))\) even with
the moving factor \(Q(n)\). Thus the entire lower bound (4), up to
\(o(n\varphi(n))\), must come from good-prime depths beyond \(D\) or
good primes beyond \(P\). The below-cutoff non-repetition mechanisms of
#451 still cost at most \(S_{\mathrm{good}}(P)\).

For every prime-power square \(n=q^{2h}\) we have \(Q(n)=n/q\), hence
\(P=n^{7/3-\epsilon}/q\). This recovers the old exponent at \(h=1\);
for \(h\ge2\) it gives exponent at least \(25/12-\epsilon\), above
the previous \(11/6-\epsilon\). For arbitrary odd squares one has
\(Q(n)\ge n/(r\prod_{\ell\mid r}\ell^{v_\ell(\lambda)})\ge n/r^2\), where
\(r=\operatorname{rad}(n)\). The last product divides \(\lambda\le r\).
In particular \(r\le n^\rho\) gives exponent at least
\(7/3-2\rho-\epsilon\) for any fixed \(\rho\le1/2\). When \(Q(n)\) is
small the unconditional #451 exponent \(4/3-\epsilon\) is retained.

## Scope and next obstruction

The bound removes large relative defect, even with unrestricted depth,
but cannot bound the full-depth mass at **small** defect. For split
primes \(J=1\), there is no relative compression and the trace step
has no gain. Nor does a prime above the new cutoff automatically have
odd valuation. The remaining goal is a parity obstruction or a new
bound on deep even mass in the small-defect sector; no new degree
coverage, universal nonsquareness or formal endpoint is claimed.

Replay `python3 Yamamura/Research/check_full_depth_lift_defect.py`,
`lake exe cache get`, `python3 -m unittest discover -s tests`,
and `python3 scripts/verify.py`.
Lean scope: Abel's identity, strict nonvanishing of the actual harmonic
row, clipping and modulus transfer. The number-field and analytic
mass bounds (1)–(5) are prose. No Target, Result, proof graph, workflow
or verifier changes.

## Lean verification status

`Yamamura.Research.FullDepthLiftDefect` compiles under Lean 4.36 and is kernel-checked: Abel summation identity and nonvanishing of strictly decreasing real harmonic rows at every nontrivial root of unity with order dividing the row length — the trace-row nonvanishing core. Registered as graph node `full-depth-lift-defect-input`. Number-field trace/ideal bridges and global analytic bounds remain unformalized.
