# Complete private square-seed independence by a squarefree lower index

Refs #1 (target/exploration), #63, #89, #141, #150, #155, #156. Primary role: mathematical research. Candidate prose proof; not Lean checked. No Target, Result, graph or route change.

## The remaining squarefree case

Let s=tp be odd and squarefree with t>1, p prime and ord_p(2)=2t^2. This includes the last unresolved class of #156 (its extra quadratic-residue filters are unnecessary here). Write

    C_s=(2^(s^2)+1)/3,
    U=Phi_(2s)(2).

**Claim:** There is a prime l with ord_l(2)=2s and odd v_l(C_s), and l divides no C_u with positive odd u<s.

Proof. For any odd squarefree s>1 the cyclotomic product formula gives

    Phi_(2s)(2)=prod_(d|s) (1+2^d)^mu(s/d).

All factors are odd. Every factor with d>1 is 1 modulo 8, since d>=3. The factor d=1 is 3, whose inverse modulo 8 is also 3. As mu(s)=+1 or -1, we obtain

    U=3 mod 8.

In particular U is a positive nonsquare integer. This calculation uses only the squarefree radical itself, not the square-root gap for the top index.

Recall the LTE support lemma (#141): for an odd prime r dividing Phi_N(2), either ord_r(2)=N or N=ord_r(2)*r^j for j>=1. In the second case v_r(Phi_N(2))=1. To see this, let f=ord_r(2), and apply Mobius inversion to 2^h-1 using v_r(2^h-1)=v_r(2^f-1)+v_r(h/f) for f|h and zero otherwise.

If a prime r divides U nonprimitively, then r divides s, j=1 (s squarefree), and ord_r(2)=2s/r. For r<p, the latter is divisible by p>r-1, impossible since the order divides r-1. Indeed p>t follows directly from 2t^2 | p-1. For r=p the required order is 2t, inconsistent with 2t^2 when t>1. Thus every prime divisor of U is primitive. Since U is nonsquare, some l divides it to odd valuation, and ord_l(2)=2s.

Now l>=2s+1>s. The integer 2^(s^2)+1 is the product of Phi_(2d)(2) over d|s^2, including d=s. No other factor in this product is divisible by l: by the same support lemma its index would have to be 2s*l^j for j>=1, impossible since l does not divide s^2. Also l!=3. Therefore v_l(C_s)=v_l(U) is odd. Finally if l divides C_u for any positive odd u, then 2^(u^2)=-1 mod l implies s|u^2, hence s|u because s is squarefree. In particular u>=s. This proves privacy. QED.

The key distinction is that for a squarefree seed, order 2s, rather than 2s^2, already forces the required divisibility of the root u. Reducing all prime exponents of the cyclotomic index from two to one retains that divisibility while making the mod-8 obstruction elementary.

## Combined theorem for every odd square seed

Assuming the candidate cyclotomic gap theorem of #141 and adjacent-factor gap of #150, we obtain for **every odd s>1**, with no exceptions, a prime l with odd v_l(C_s) and l not dividing any earlier C_u. Here is an exhaustive dependency audit.

1. The top factor V=Phi_(2s^2)(2) is nonsquare by #141: use r=rad(s), k=s^2/r>=r in its square-root gap. Any nonprimitive divisor is uniquely the largest prime p of s, has valuation one, and satisfies ord_p(2)=2t^2 with s=tp^a and p not dividing t. If there is no nonprimitive divisor, an odd valuation of V is primitive and private. If p!=1 mod8, V/p is nonsquare because V=1 mod8 and p is an odd unit. Its odd primitive valuation is again private.
2. If p=1 mod8 and a>=2, #150 pairs Phi_(2t^2 p^(2a-1))(2) and V. Their nonprimitive factors multiply to p^2, their product is nonsquare by the adjacent gap, and a primitive odd valuation at either index forces s|u by the ceiling of half the prime exponents. Both orders exceed p, so no other cyclotomic factor of 2^(s^2)+1 can add a nonprimitive contribution at the same prime.
3. If a=1 but some prime r divides t at least twice, #156 lowers the index to 2s^2/r, preserves the half-ceiling, and has no nonprimitive divisor (order at p would be 2t^2/r, not 2t^2; smaller primes cannot have order divisible by p^2). The gap in #141 still applies, because (s^2/r)/rad(s)>=rad(s). Hence there is a private primitive odd valuation.
4. Otherwise s is squarefree and the claim above closes the case. The case t=1 cannot remain in the p=1 mod8 branch: order 2 implies p=3.

Thus the entire infinite family of squareclasses [C_s] in Q^*/Q^{*2}, odd s>=3, is linearly independent over F_2: take the largest seed in any nonempty finite relation and its private prime. In particular for Y>=3 the rank is exactly floor((Y-1)/2), not merely the near-full rank of #141/#150. For any fixed finite set of J odd seeds, the quadratic sign vectors at unramified primes all have relative natural density 2^(-J), by the independent multiquadratic characters and PNT in fixed arithmetic progressions. This improves the auxiliary seed statement only; it does not establish pointwise discriminant nonsquareness.

The new lower-index argument does not depend on the reciprocity search #155 or any of the six-prime filters #156. Those are useful independent controls of the more restrictive top-factor question. No claim is made that V/p itself is nonsquare for every exceptional s.

## Exact audit and reproduction

Python 3.13.5, standard library only:

    python3 Yamamura/Research/check_squarefree_private_seed.py

Executed locally (1.32 s, peak RSS 97736 KB):
- 404 exact cyclotomic values for every odd squarefree 3<=s<=1001; all 3 mod8 and nonsquare. Three nonprimitive controls and 401 coprime controls; exact gcd with s agrees with the order criterion, including valuation one when nonprimitive.
- 26,774 progression pairs p=1 mod 8t^2 with p<=10^6 and odd squarefree t>1. Six actual exceptional prime/order pairs pass the lower-index exclusion; the sieve is exhaustive in this scope.
- Explicit Lucas primality and exact order controls for (t,p)=(7,4363953127297) and (21,3529), including p>t and ord_p(2)!=2t. For s=74109 the exact 42336-bit lower-index cyclotomic value is 3 mod8, coprime to s and nonsquare.
- The much larger example is certified by the general lower-index proof and modular order calculation, not by constructing its enormous cyclotomic value.

These checks verify the elementary new branch and selected controls, not the analytic gap theorems of the dependent PRs or the full conjecture. No complete factorization or probabilistic primality assumption is used.

Lean/lake/elan absent; Lean, cache, repository unittest and verifier NOT RUN. First formal goal: the cyclotomic product identity modulo 8 for odd squarefree s, then LTE support and s|u^2 implies s|u. The combined theorem also requires kernel formalization of #141/#150's square-root gaps. Next:

    lake exe cache get
    python3 Yamamura/Research/check_squarefree_private_seed.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining central obstacle: a private prime l supplied by any of these arguments exceeds s and may exceed s^2, so it need not be in an admissible local leading band for the prescribed degree s^2. Full character rank for fixed seeds still does not give a pointwise witness in a degree-dependent interval. The next goal is to exploit the full rank in a uniform sieve or prove a direct link between primitive support and discriminant nonsquareness. No claim of literature priority.
