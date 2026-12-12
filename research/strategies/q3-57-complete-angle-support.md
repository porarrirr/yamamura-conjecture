# Complete Q3 collision support and a weighted-jet angular witness above a billion

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652794550),
[weighted follow-up](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652859524).
This resolves the rational survival of the actual $d=57$ angular place
in [#797](https://github.com/porarrirr/yamamura-conjecture/pull/797).
It also checks all internal collision primes at $59^2$, extending the
cross-layer and opposite-label checks of #719 and #671. Both degrees
were already known nonsquare; the new claims describe their full
collision support and high private odd valuations.

## All-prime checks at the actual degrees

For $n$ odd square, $A=L_nF_n$, write for each $d\mid n$, $d>1$,
$$
  W_d+T J_d=\prod_{\Phi_d(x)=0}(A(x)+T)\pmod{T^2}.
$$
Exact integer norm computations give $\gcd(W_d,J_d)=1$ for every
packet, $\gcd(W_d,W_e)=1$ for every pair of packets, and
$\gcd(W_d,2n)=1$ throughout at both $n=3249$ and $3481$.
Therefore $\gcd(W,J)=1$ for the complete scalar first jet.
These are integer gcds without a cutoff on rational primes.
Each of the eight $W_d$ at $57^2$, and both at $59^2$, fails the
exact integer square test. Hence the full discriminants have
respectively at least eight and two **distinct private odd
rational valuations**, without needing to enumerate the primes.

There are no collision primes at either degree. The two products
over the complete collision set are therefore $(+,+)$, not
the simultaneous $(-,+)$ target from #695. This restriction is
established for these two fixed degrees only. The packet lengths
are checked in the replay, including the top pair at $59^2$,
with 17,119,012 and 17,114,021 bit coefficients.

## Root reconstruction over the whole unfactored norm

For one packet $d$ with $W=W_d>1$, $J=J_d$ and $\gcd(W,dJ)=1$,
compute the weighted first coefficient
$$
 K=[T]\prod_{\Phi_d(x)=0}(A(x)+T(1-x)).
$$
For every $p\mid W$ the cyclotomic algebra is unramified
at $p$. Work in a common unramified splitting completion.
Since $W$ vanishes mod $p$ but $J$ does not, exactly one
geometric residue root has $A=0$. Frobenius fixes this unique
root, so its lift $z$ is in $\mathbb Z_p$ and the other factors
are units. In particular $e=v_p(W)=v_p(A(z))$.
Modulo $p^e$ every term in either first coefficient that
retains the factor $A(z)$ vanishes. The sole surviving term
is the regular unit product for $J$ and $(1-z)$ times that
product for $K$. Hence
$$
 r=1-KJ^{-1}\pmod W
$$
reduces at every prime power $p^e\parallel W$ to that unique
lifted root. It satisfies $\Phi_d(r)=A(r)=0\bmod W$;
it is the unique simultaneous root modulo $W$ by Hensel
uniqueness and CRT. This argument uses no separability over a
non-field integer modulus, and applies at arbitrary depths.

For any weight $B(X)$ with unit values on these contacts, its
aggregate angular symbol is therefore the ordinary Jacobi symbol
$(B(r)/W)$, with the prime multiplicity exactly equal to the
actual stationary depth. At $n=3249,d=57$ the weighted root
has 167,233 bits, both congruences check directly, and
$( (1-r)/W_{57})=-1$. This independently verifies the negative
primitive aggregate angle of #797 without applying real-field
reciprocity or factoring a norm. Since all the rational valuations
in this packet are private, a negative angle forces an odd **full**
valuation at a negative-marker prime.

The complete prime screen through $10^9$ finds no prime factor
of $W_{57}$. A prime factor must be $1\bmod57$ because the
unique geometric contact is rational modulo the prime and has
order 57. Among the 1,412,035 primes in this progression through
the bound none divides $W_{57}$, so the negative-marker odd
valuation is strictly **above one billion**. Its prime is not
identified here.

## Verification and limit

Use the exact helper from pinned [#785](https://github.com/porarrirr/yamamura-conjecture/blob/ff88c4d61935246ae023278fcbeb65d603c02b2c/Yamamura/Research/check_q79_relative_base.py)
on the Python path. The manuscript checker works only with the actual
constant-one weights.

    YAMAMURA_JET_BLOCK_BYTES=125829120 python3 Yamamura/Research/check_q3_complete_angle_support.py --prime-limit 1000000000
    python3 scripts/verify.py

The Python replay checks all integer gcds, unweighted and weighted
jets, the unfactored root, its Jacobi sign and the complete prime
screen, with two independent fully split direct polynomial products
per degree. The Lean module checks the first-jet extraction and
unit-division identity over any commutative ring; it does not
formalize the large integer computation or the local-field step.
Nothing here bounds all possible collisions at arbitrary degrees.
At a prime dividing a scalar first-jet gcd, one cannot reconstruct
a singleton root this way; the mixed-depth genuinely colliding
sector remains a separate problem.
