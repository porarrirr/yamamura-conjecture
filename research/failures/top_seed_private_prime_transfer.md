# Maximum-index private seed primes need not witness the actual discriminant

Refs #1, #141/#162/#164/#201, #62/#73/#96/#181/#231. Mathematical research, target/exploration. This is a precise failure of a proposed transfer, not a counterexample to the target or to seed independence.

## Refuted auxiliary claim

For every odd square n=s^2 in the hard dyadic quarter, if a prime p of odd valuation in C_s=(2^n+1)/3 has exact order ord_p(2)=2n (hence private among all earlier square seeds), then the actual discriminant is nonsquare in Q_p. Even the weaker assertion that such a p divides at least one actual norm N_d=Res(Phi_d,L F_n), d>1 dividing n, is false.

## Counterexample

n=441=21^2 lies in the hard quarter since 384<=441<448. p=3529 is prime by trial division to 59. The exact order of -2 mod p is 441 (check powers for the proper divisors), and 2^441 mod p^2=9905902, which is -1 mod p but not mod p^2. Hence v_p(Phi_882(2))=v_p(C_21)=1, and p cannot divide C_t for any odd 1<t<21: ord_p(-2)|t^2 would imply 21|t.

Let L=lcm(1,...,441). Exact modular resultants of the integer polynomial L F_441 with the eight cyclotomic polynomials are:

| d | N_d mod 3529 |
|---|---:|
| 3 | 437 |
| 7 | 3006 |
| 9 | 66 |
| 21 | 2008 |
| 49 | 2777 |
| 63 | 1441 |
| 147 | 1955 |
| 441 | 745 |

Each entry is nonzero and has Euler criterion +1. Their product is 1727 mod 3529, also a square unit. Because disc(F_441)=441 L^(-440) prod N_d, the discriminant is square in Q_3529. All valuations are zero; this obstruction is different from odd/odd valuation cancellations in #73/#181. No norm-squareclass independence theorem for the actual N_d is refuted by this example.

A second, lower-order example: n=49, p=43. ord_p(-2)=7, v_p(C_7)=1, p divides neither C_3 nor C_5. Although p<=n, normalization by L still gives actual residues N_7=35 and N_49=1 mod43, both square units. The scalar 49 L^(-48) is a rational square (even though L is divisible by 43), so the actual discriminant is square in Q_43. This example concerns the lower-order private seed construction of #162/#164.

For contrast, the same maximal auxiliary seed at n=441 has p=883 with total actual valuation one, and hence a genuine witness. Therefore the examples refute universal transfer of each private prime, not existential selection of a suitable prime for every n. A negative Jacobi sign over the full primitive part is also not necessary: at n=25 both primitive primes are witnesses yet the product Jacobi sign is +1. The band-free composite-modulus bridge and exact gcd stabilization criterion are in research/strategies/top_cyclotomic_seed_norm_bridge.md.

Replay: python3 Yamamura/Research/check_top_cyclotomic_transfer.py (standalone Python 3.13.5/SymPy 1.14.0 local replay passed). Lean/cache/repository tests/verifier NOT RUN; first formal goal exact multiplicative order then finite resultant congruences and local-square criterion. No target/route/graph changes.