# Degree-selected primes dividing the neighboring roots can all be silent

Refs #1 (target, exploration), #202/#392 (actual unit criterion) and
the strategy note diagonal-frobenius-transfer.md.

**Disproved auxiliary rule:** for every third-dyadic-quarter odd square
\(n=s^2\), some prime dividing \(s(s^2-1)\) gives a nonsquare local
discriminant. Allowing the full exact local squareclass, not just the
first residue, does not repair the rule.

Take \(s=5\) or \(s=7\), so \(n=25\) or 49. The candidate primes
are \(2,3,5\) and \(2,3,7\), respectively. Let
\(A=L F_n\) with \(L=\operatorname{lcm}(1,\dots,n)\), and calculate
\(R=\operatorname{Res}(A,G_n)\) over the integers. The disc squareclass
is exactly that of \(R\), since \(n L^{1-n}\) is a rational square.
At each listed prime \(R\) is a unit with residue 1 modulo \(p\),
or modulo 8 at 2. In contrast the actual primes 751 and 19 respectively
give nonsquare local classes. Replay
python3 Yamamura/Research/check_diagonal_frobenius_transfer.py.
These are counterexamples to the selector, not the conjecture.

The obstruction is not only at small degrees: the strategy note
proves infinitely many actual hard degrees \(s=2p^{2j}-1\) for each
fixed \(j\ge1\) where the **entire** \(s+1\) side is silent, and
infinitely many \(s=2p^{6j}+1\) where the entire \(s-1\) side is silent.
It does not assert simultaneous silence of both sides infinitely often.
