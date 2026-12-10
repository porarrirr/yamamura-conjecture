# An actual conductor-189 marked split pair can have square rational angular unit

Refs #1/#493/#502 and [the fixed 189 probe](../strategies/conductor-189-above-degree.md).
The prime p=379≡1 mod 189 splits even in the full 189 cyclotomic field.
For each degree below its whole nonidentity stationary gcd is exactly
S=(X−369)(X−301) in F_379[X], for the short log H_68.
Both roots have order 189 and their cubic η values are 281 and 83,
distinct. The two β residues are 247 and 100, with Legendre signs
− and + respectively. This is a genuinely marked pair for the same
probe that detects the above-degree residual, not just an unmarked
even valuation.

| a,b in n=3^(2a)7^(2b) | e | r | first digits | complement | angular unit |
| --- | ---: | ---: | --- | ---: | --- |
| 20,121 | 86 | 184 | (47,106) | 210 | 180, square |
| 20,2 | 8 | 215 | (144,218) | 18 | 346, nonsquare |

Both rows are exact strict Q3, with only two depth-one stations in
the **entire** resultant. The valuation is 2. The rational unit is the
complement times the two first digits, modulo 379; monomial and leading
coefficient factors, n, and normalization are all squares for these
odd squares, as in the exact complement formula of #498. The script
computes the two top layers directly at Teichmüller lifts, and uses
the resultant of H_68/S and G/S plus the residual G'/S' on S to
compute the complement, where G=(X^n−1)/(X−1).

Both rows recur: fix a=20. Preserve n modulo p and the unit order of
X in the finite polynomial quotients for the full gcd and complement.
Those quotient degrees are at most 68, and v_7(p^f−1)=1+v_7(f)≤3
for f≤68; the nilpotent kernel is a p-group. Both seeds have
v_7(n)≥4, so an arithmetic progression in b preserves these
congruences. Homogeneous recurrence on the two logarithmic phases
preserves the strict binary and the base-379 two-digit windows.
Here p≡1 mod 189, so a changing leading exponent does not rotate the
Teichmüller roots.

Thus even a fully split, marked, same-conductor 189 parity pair with
no other stationary roots need not yield a rational local witness.
This is a failure only **below the degree**; the above-degree claim is
not refuted and no rational-square degree has been found.

Replay with python-flint 0.9.0 and SymPy 1.14:
`python3 Yamamura/Research/check_189_marked_pair.py`.

## Lean verification status

`Yamamura.Research.Conductor189AboveDegree` compiles under Lean 4.36 and is kernel-checked: the exact symmetric cap criterion — with `xyz = 0` in a domain, `xy+xz+yz = 0` iff at least two labels vanish, the internal two-label collision cap input — marked pair character tables, station order certificates, and degree examples. Registered as graph node `conductor-189-above-degree-input`. Number-field norms, Hilbert reciprocity, and recurrence bridges remain written proofs.
