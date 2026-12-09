# Complete the degrees n=9q for prime q

Refs #1 (target, exploration), #2 (local resultant), #54 (formalization
of derivative/discriminant), and Cullinan–Gajek-Leonard,
[INTEGERS 25 (2025), #A39, Theorem 5 and §5, item 2](https://math.colgate.edu/~integers/z39/z39.pdf#page=10).
Primary role: mathematical research. This closes the three finite cases
left computationally infeasible in that item, using a small local
certificate in place of a full discriminant calculation.

## First-band certificate

Let n=1 mod 4, p be an odd prime and b=p^e with e>=1 and b<=n<2b.
Write G_n=1+X+...+X^(n−1). In A=bF_n every coefficient is p-integral.
The only k in [1,n] divisible by b is k=b, so A reduces to X^b
modulo p; the constant b reduces to zero. Therefore
Res(G_n,A) reduces to Res(G_n,X^b)=1: G_n has constant term 1, and
the possible sign is positive since n−1 is even. This does not require
G_n to split or be separable modulo p. By the discriminant identity,
b^(n−1) disc(F_n)=n Res(G_n,A), whose reduction is n.
The scaling b^(n−1) is a rational square. If n mod p is a nonzero
nonsquare, the scaled discriminant cannot be a rational square:
a square root of a p-adic unit square must be a unit, so its reduction
would be a square. This proves the certificate independently of the
degree of the resultant.

| q | n=9q | p | e | p^e | n mod p (nonsquare) |
|---:|---:|---:|---:|---:|---:|
| 5 | 45 | 23 | 1 | 23 | 22 |
| 37 | 333 | 13 | 2 | 169 | 8 |
| 229 | 2061 | 41 | 2 | 1681 | 11 |
| 7129 | 64161 | 191 | 2 | 36481 | 176 |
| 98481394090065580021 | 886332546810590220189 | 11 | 20 | 672749994932560009201 | 2 |

The 333 row is a short independent certificate for a case already
settled in §5. The last three rows are the missing cases there.

## Exhaustion for the full family

If n=9q is not 1 mod 4, apply Proposition 1 of the paper. The only
prime q<=9 with q=1 mod 4 is 5, covered by the table.
For q>9 with q=1 mod 4, Theorem 5 applies unless q divides a numerator
of X(9) or Y(9). Computing the former by the determinant in
Z[X]/(1+X+...+X^8), then reducing the fraction, gives
\[
 X(9)=\frac{37\cdot229\cdot367\cdot Q}{2^{24}3^{16}5^8 7^8},
 \quad
 Y(9)=\frac{7129}{2520},\qquad Q=98481394090065580021.
\]
All stated numerator factors are prime; 367 is 3 mod 4 and is not
an exception in this case. This leaves exactly the four q>9 rows above.
Hence disc(F_(9q)) is nonsquare for every prime q, and the published
alternating-group containment implies S_(9q). This is a theorem for
the family, not a proof of Yamamura's conjecture at all degrees.

## Replay

Run: node Yamamura/Research/nine_times_prime_certificates.js.

Hosted V8 exact BigInt replay passed. The script independently
computes X(9) and Y(9), verifies all five band inequalities, and
checks each nonsquare both by Euler's criterion and by enumeration.
For the large prime Q, it verifies the full factorization
Q−1=2^2·3^4·5·7·1049·8278766717447; the last factor is verified
prime by exhaustive trial division. The script checks for each
prime r|Q−1 that a^(Q−1)=1 mod Q and
gcd(a^((Q−1)/r)−1,Q)=1 for a small base a. For any prime divisor ell
of Q, these conditions force the order modulo ell to contain the
full r-power of Q−1 for each r, so Q−1 divides ell−1 and ell=Q.

Standalone Node, Lean, cache, standard unit tests and repository
verifier not run. The unique-positive-multiple arithmetic underlying coefficientwise first-band reduction is kernel-checked in `Yamamura.Research.PowerBandMultiples`. First remaining formal obligation: coefficientwise first-band
reduction with a p-integral coefficient model; then use #54's
discriminant identity, the monic resultant and closed modular checks.
Next: lake exe cache get; python3 -m unittest discover -s tests;
python3 scripts/verify.py. Target, graph and active route unchanged.
