# Fixed entire collision data and arbitrary dyadic precision do not determine the odd signs in the constant pencil

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7651075134); follows #695/#698 (derivative-preserving shifts), #774 (weighted corank-two sign reduction) and #775/#778 (actual dyadic constraints). This is a refutation of a proposed data-only inference in the **constant pencil**, not of Yamamura or of any statement requiring constant one.

## Exact conclusion at one fixed degree

Take the actual cleared coefficients A=L_25 F_25 at n=25
(strict Q3), and allow only a constant shift A+c. For
every dyadic precision K≥3, all four total sign pairs
(++,+−,−+,−−) are realized by shifts with the following
identical data:

* exact nonconstant coefficients and derivative L_25 G;
* exactly the same **complete** odd collision support
  {151,251}, corank 2 at each, and exactly the same
  integer scalar pencil content gcd(W,J_0)=37901;
* precisely two depth-one contacts at each collision,
  full valuation 2 and a square local determinant there;
* equality with the constant-one input modulo 2^K of
  W and **every integral weighted jet J_e**, not just their
  pairwise differences;
* a surviving valuation-one witness at 4572551 outside
  that complete collision set.

One may also preserve arbitrary finite precision at any
prespecified finite set of primes outside {31,151,251},
by enlarging the zero-shift modulus. Equality at every
dyadic precision means a family of shifts exists for
each finite K, not that one nonzero integer shift is
indistinguishable in the exact 2-adic topology.

## Proof and local rows

Let R(T)=Res(G,A+T), with Delta=abs Res(R,R').
Exact characteristic pencil and adjugate arithmetic gives
Delta≠0, gcd(R(0),R'(0))=31, and v_4572551(R(0))=1.
At any p∤25, a collision for any shift forces a repeated
root of R modulo p and hence p|Delta. Freeze all prime
components of Delta except 31,151,251, including p=5 and
the square of the witness prime. At 31 take c=1 mod31;
the exact stationary gcd there becomes 1. At 151 and 251,
use the following shift residues, roots, regular product R_p,
and divided p² digits. Values refer to the **cleared**
polynomial; normalizing by L is not needed.

| p | c mod p² | roots | R_p | divided digits | full unit | signs |
| --: | --: | :-- | --: | :-- | --: | :-- |
| 151 | 22656 | 124,44 | 68 | 3,126 | 34 | −,− |
| 151 | 22737 | 81,98 | 150 | 111,125 | 17 | +,+ |
| 251 | 62980 | 123,94 | 39 | 83,174 | 245 | −,− |
| 251 | 62899 | 219,249 | 185 | 37,13 | 131 | +,− |

Each entire stationary gcd is the listed split quadratic;
the regular product is a unit. At each root the residue
evaluation and its actual Teichmüller lift agree mod p²
by stationarity. Their digits a,b are units with a+b also
a unit, so W has valuation 2 and the first derivative J_0
valuation 1. The full normalized determinant R_p a b
is square in all four rows. The two signs are
chi_p(−a b) and chi_p(−a b (1−x)(1−y)).
Multiplying the two rows independently gives all four
distinct pairs. For any choice CRT gives a nonempty class:
```
c ≡ 0 mod lcm(Delta_(31·151·251)-free, 5, 4572551², 2^K),
c ≡ 1 mod 31,
c ≡ selected rows mod 151²,251².
```
No factorization of Delta is needed. At p=5 the original
A is a unit, and the (1−X) multiplier can cause only a
corank-one mark, not a collision. Thus there are no other
odd collision sites. The exact scalar content is the
product 151·251. W(c) remains odd and the prescribed
witness remains simple.

The weighted integers J_e(c) are coefficients of the
integer polynomial Res(G,A+c+T X^e), so fixing c mod 2^K
fixes every weighted jet as well as W mod 2^K. The
unchanged derivative and arithmetic equality are exact,
not a surrogate rescaling. That is why a bridge from
finite jet congruences plus even, square-local collision
data alone cannot distinguish even the four different
outcomes in this family. It must use more of the fixed
constant-one harmonic arithmetic than such congruences.

## Replay
```sh
python3 Yamamura/Research/check_fixed_support_sign_freedom.py 256
python3 scripts/verify.py
```
The Python replay computes the exact whole characteristic
pencil, its discriminant and first-jet gcd, the CRT shifts,
the entire modular critical gcds, the independent lifted
digits, all four exact W and collision contents, and seven
dyadic residues including actual *exact* J_0 through J_5
from rational cyclic inverse before reducing modulo 2^256.
Lean checks polynomial evaluation congruence for any
integer polynomial and all tabulated Hasse characters.
The determinant and CRT polynomial links are written proofs.
