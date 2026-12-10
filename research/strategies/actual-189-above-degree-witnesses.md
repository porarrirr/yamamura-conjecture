# Two uncancelled marked primes above the actual degree

Refs #1 ([scope 7574714817](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7574714817)), #181/#504/#507/#509/#517. Mathematical research, exploration. This resolves the concrete #504 external-cancellation gap at n=1750329, not for other degrees.

At actual strict-Q3 n=1323²=1750329, both **p=103418533 and p=438521581** are above-degree witnesses. Each has precisely one stationary root, of conductor 189 and depth one. The active beta label is negative at both, and every other conductor is a unit. This is new marked above-degree noncancellation, not the first proof of nonsquareness for this n (#181 already uses 7).

## Discovery and direct p² arithmetic

The exact integer R_189 from #517 (272696107 bits), intersected by gcd with the product of 1,715,686 eligible primes 100000000<p<=500000000 in {1,4,16} mod 63, yields 45351258595860673, the product of both primes. Discovery can be replayed with #517's `--exact-scan 100000001 500000000`. The certificate below is independent of this expensive search.

| p | sole root z mod p | eta on label | beta on label | F_n(z)/p mod p |
|---:|---:|---:|---:|---:|
| 103418533 | 101661808 | 78599707 | 56998043 | 7641937 |
| 438521581 | 244925164 | 103603668 | 333161794 | 45119055 |

Trial division certifies primality. Power tests at 189, 63 and 27 give exact order 189. The beta computation uses #504's eta and conjugate (14+eta−eta²)/2; the Legendre sign is -1 in each row. The last column evaluates the **original** F_n at the integer representative z modulo p², by exact factorial-prefix batch inversion and Horner evaluation. Because p>n, the n-th root of unity lift xi of z is unique; F_n'(z)=G_n(z)=0 mod p, so F_n(xi)=F_n(z) mod p². The quotient shown proves depth one.

## Complete station mask, no support cutoff

Both primes are 1 mod rad(n). At such a prime, a primitive d-th root (d|n) has residue degree f=d/gcd(d,p−1) by odd-prime LTE. Write L=gcd(n,p−1). Then f|n/L and y=x^f is in F_p, with X^f-y the irreducible minimal polynomial of x. Conversely the eligible y are L-th roots whose orders contain the full q-part of L for each q|f. Any root of X^f-y then has order d=f*ord(y) with this residue degree. Exclude y=1: for f=1 it is the omitted critical coordinate, and otherwise it is ineligible.

For every f|n/L write F_n(X)=sum_(r=0..f−1) X^r B_r(X^f) mod p. All B_r(y) vanish exactly when the entire orbit is stationary. The checker folds each B_r modulo Y^L−1, gcds every row against G_L, and removes roots of Y^(L/q)−1 for q|f. At the two primes L=567 and L=1323 respectively; the f=1 mask is just Y−z and every f>1 mask is 1. This direct replay uses F_p, independent of the degree-three splitting base used during discovery.

Therefore all other stationary values are units. Scaling to actual R_d by L_n=lcm(1,...,n) is by p-units. At each p we have v_p(R_189)=1, every other v_p(R_d)=0, and the full discriminant valuation is one. Neither marked column is canceled.

## Verification and remaining scope

Replay `node Yamamura/Research/check_actual_189_above_degree_witness.js`. Hosted V8 PASS (a few seconds; no huge integer norm is needed). Lean/cache/tests/full verifier NOT RUN. First formal goal: the binomial orbit-degree bridge, exact modular masks, and stationary Taylor. The degree n=1750329 is now settled for the above-degree approach. For other Q3 odd squares, a degree-adaptive witness or proof excluding actual cap collisions remains open.

## Lean verification status

`Yamamura.Research.Actual189AboveDegreeWitness` compiles under Lean 4.36 and is kernel-checked: the orbit-degree bridge (`z^189 = 1` forces `orderOf z ∣ 189`), exact-order lower-power nontriviality for `0 < d < 189`, depth-one valuation parity (`v = 1` is odd, blocking square cancellation), exact primality certificates for both witnesses `103418533` and `438521581`, modular mask bounds, and conductor splitting `189 = 27 * 7`. Registered as graph node `actual-189-above-degree-witness-input`. The segmented prime-pool search, exact `F_n(z)/p` residue computation, and full binomial masks remain unformalized.
