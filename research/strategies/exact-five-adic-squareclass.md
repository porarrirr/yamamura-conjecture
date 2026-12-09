# Exact 5-adic square classes of truncated logarithmic discriminants

Refs #1, complements #2 and #12. Mathematical research; candidate. The first two `H_m` factor identities over `F_5` are Lean verified, while the harmonic tree, remaining factors, and resultant valuation arguments are not. The target and active route are unchanged.

## Theorem (prose)

Let n>=5, n=1 mod 4, a=v_5(n), d=n/5^a, e=floor(log_5 n), q=5^e, m=floor(n/q) in {1,2,3,4}. Write D=disc(F_n), h_k=sum_{i=1}^k 1/i, G_k=sum_{i=0}^{k-1} X^i, A=q F_n. Define t=0 except if m=4 and a>0, when t=e+v_5(h_d)-a. Then

    v_5(D) = a-e(n-1)+(5^a-1)t,
    5^(-v_5(D)) D mod 5 =
        d                  if m=1,2,3;
        d^2                if m=4 and 3 does not divide d;
        4d^2               if m=4 and 3 divides d.

In particular D is a nonsquare in Q_5 if and only if a is odd, or m<=3 and d mod 5 is 2 or 3. Every n=1 mod 4 with odd v_5(n) therefore satisfies Yamamura's conjecture by the published alternating-group containment. For every odd square n, D is a square in Q_5 (n=1 separately D=1). Thus no refinement of the 5-adic test can witness any odd square degree. This is a local obstruction, not a global counterexample.

## Proof

The resultant identity D=n q^(-(n-1)) Res(G_n,A) follows from F_n'=G_n and n=1 mod 4 (Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, equations (2),(6)). In F_5[X], A=H_m^q with H_m=sum_{i=1}^m X^i/i, and G_n=(X-1)^(5^a-1) G_d^(5^a). Write G_n=G_{5^a} B, B monic, so B mod 5=G_d^(5^a).

The four H_m factor as follows in F_5[X]:

    H_1 = X
    H_2 = X(1+3X)
    H_3 = X(1+X)(1+2X)
    H_4 = X(1-X)(1-X+X^2).

The first two identities are kernel-checked in
`Yamamura.Research.FiveAdicHarmonicFactors`; the `H_3` and `H_4` identities
remain unformalized.

The nonzero roots of the linear factors other than 1 have order 2 or 4; those of X^2-X+1 have order 6 (they satisfy X^3=-1 and are not -1). Since d is odd, 5 does not divide d, and G_d(1)=d is nonzero mod 5, every H_m is coprime to G_d. Consequently Res(B,A) is a 5-adic unit with residue Res(G_d,H_m) (Frobenius exponents act trivially on F_5).

For any scalar c in F_5, product over nontrivial d-th roots z of (1+cz) equals (1+c^d)/(1+c) for d odd and c != -1, by the factorization of X^d-1. In particular for c=1,2,3, the quotient is 1, since d=1 mod 4. The product of the nontrivial roots z themselves is 1. This gives Res(G_d,H_m)=1 for m<=3. For m=4 the factor 1-X contributes d. For the quadratic, let its roots be alpha, beta, with alpha beta=1 and alpha+beta=1. The product of its evaluations over nontrivial d-th roots is

    (1-alpha^d)(1-beta^d)/((1-alpha)(1-beta)).

The denominator is 1, and the numerator is 1 when d=1 or 5 mod 6, and 4 when d=3 mod 6. Thus the residue of Res(B,A) is d or 4d as asserted. All residues are nonzero.

If m<=3 then H_m(1)!=0, so the other resultant Res(G_{5^a},A) is a unit congruent to H_m(1)^(q(5^a-1))=1. If a=0 that resultant is 1 for every m. It remains to treat m=4, a>0.

### Finite harmonic tree

For k>=1 and 0<=r<5, h_{5k+r}=h_k/5 + sum_{1<=i<=5k+r, 5 not dividing i} 1/i. The latter summand is 5-integral. If v_5(h_k)<=0, all five children have valuation v_5(h_k)-1. Consequently positive-valuation nodes are obtained by expanding only positive nodes starting with 1,2,3,4. Exact rational calculation yields

    k             1 2 3 4
    v_5(h_k)      0 0 0 2
    k             20 21 22 23 24
    v_5(h_k)      1   0  0  0  1
    k             100..104,120..124
    v_5(h_k)      0 for every entry.

Hence the only positive nodes are 4,20,24, all even. This also agrees with the known J_5 result of Eswarathasan and Levine (see Sanna, On the p-adic valuation of harmonic numbers, J. Number Theory 166 (2016), https://doi.org/10.1016/j.jnt.2016.02.020; the finite calculation above is independent of the literature). Since d is odd, v_5(h_d)<=0. Iterating the r=0 recurrence gives v_5(h_n)=v_5(h_d)-a<0. Therefore v_5(A(1))=e+v_5(h_d)-a=t, with 0<=t<=e-a.

### Ramified factor

For a primitive 5^j-th root z (1<=j<=a), put pi=z-1. The cyclotomic polynomial Phi_{5^j}(1+T) is Eisenstein, hence v_5(pi)=1/(4*5^(j-1)). Coefficientwise integration of F_n'(1+T)=((1+T)^n-1)/T gives

    A(z)-A(1)=q sum_{k=1}^n binom(n,k) pi^k/k.

If b=v_5(k), binom(n,k)=n/k * binom(n-1,k-1) gives the lower bound e+a-2b+k/(4*5^(j-1)) on the kth summand's valuation. This is at least e+a-2b+5^b/(4*5^(j-1)). The consecutive difference of this last function of b is 5^(b-j+1)-2, negative for b<j and positive for b>=j. Its minimum at j is e+a-2j+5/4>=e-a+5/4>t. Thus every z under consideration satisfies v_5(A(z))=t and A(z)/A(1) reduces to 1 in the residue field. Multiplying over the 5^a-1 nontrivial 5-power roots gives valuation (5^a-1)t; its normalized unit is 1 modulo 5 because the unit of A(1) occurs to a multiple-of-4 power and the product of the ratios reduces to 1. This argument needs only the strict lower bound, not exact minimal-term equality of #12.

Multiplying the two resultant factors gives the displayed formula for D. Since n-1 and 5^a-1 are even, v_5(D) has parity a. A nonzero rational is a square in Q_5 exactly when its valuation is even and its unit residue is a square in F_5 (Hensel). This proves the criterion. For odd square n, a is even and d itself is a square, so all four cases are local squares. QED (prose).

## Reproduction and limits

Run `python3 Yamamura/Research/five_adic_squareclass.py`. Python 3.13.5 / SymPy 1.14.0: 11 direct rational discriminants (n=5,9,...,45), 30 independent multiplication determinants modulo 5^8 (n=5,9,...,121; includes singular n=105), all matched. Finite formula sweep 249999 degrees 5<=n<=1000000, n=1 mod 4; 135668 local witnesses, 4881 singular cases m=4,a>0, 499 odd square degrees and no witness among them. Replay took 2.04 s, peak 130728 KB. An initial direct rational check through n=125 exceeded the execution timeout; modular determinants avoid that cost. The finite sweep checks predicted classifications, not independent discriminants for all degrees.

Lean 4.36 and standard repository verification NOT RUN: lean/lake/elan unavailable; git ls-remote failed DNS. First unresolved formal obligation: prove the finite harmonic tree valuation recurrence (and exact node valuations) and the remaining H_3/H_4 factor/resultant identities; then integrate the cyclotomic Taylor bound. Next command on Lean checkout: `lake exe cache get`; `python3 -m unittest discover -s tests`; `python3 scripts/verify.py`. No formal declarations or linked graph edges claimed.

Remaining obstruction: the 5-adic criterion cannot touch odd square degrees, and for the other degrees may be locally square. A degree-dependent prime or a genuinely global nonsquare argument is required. Use the classification to remove all odd-v_5(n) cases from that remaining obligation rather than spend time lifting 5-adic singular square cases.