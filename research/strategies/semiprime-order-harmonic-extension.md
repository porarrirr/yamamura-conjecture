# Further complete semiprime families and even-order composite cofactors

Refs #1 (target/exploration), #117, #123, #125. Primary role: mathematical research; orbit valuation parity arithmetic is Lean verified, while unramified fiber valuation is not. This extends #125, not an independent claim of its local norm lemma. Candidate only.

## Claims

(A) For p in {103,107,151,179}, all prime q give nonsquare disc(F_(pq)), hence the conjectured symmetric group using the published alternating containment.

(B) For p in {89,103,107,113,149,151,157,179,193}, any odd p-free m>=1 and positive odd a satisfy the conjecture at n=m p^a provided ord_r(p) is even for every prime r dividing m. The condition is vacuous at m=1. This permits composite cofactors and is strictly weaker than requiring every (p/r)=-1. For example p=89, r=5 has ord_5(89)=2 but (89/5)=+1. No claim for even a.

## Mathematical reduction

Use the published easy cases n!=1 mod4 (Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39), leaving m=p mod4. Let H_m=sum 1/k, h=floor(log_p m), A=p^(h+a) F_n. The discriminant valuation mod 2 is a+v_p(Res(G_n,A)), since n-1 is even and G_n=(X^n-1)/(X-1). Split the nonidentity critical roots by tame order d|m, wild order dividing p^a. For each nonidentity tame root eta, the entire product over the wild roots equals Res(X^(p^a)-1,A(eta X)), integral in the unramified tame field. Its integral valuation is repeated ord_d(p) times over the Frobenius orbit. That degree is even under (B)'s assumption, so the entire nonidentity tame contribution is even, independently of singular depth.

For a=1 the identity fiber excluding xi=1 has A(xi)=p^h(H_m+p)+p^(h+1)S(xi), where S(X)=sum_(r=1)^(p-1) X^r sum_(b=0)^(m-1) 1/(bp+r). As S(1)=0 mod p and S'(1)=-m mod p, every nontrivial p-th root xi has v_p(S(xi))=1/(p-1), by the unique linear Taylor minimum. Thus the valuation contribution is even unless v_p(H_m+p)>=2. This is #125's identity proof, now using the weaker even-order assumption.

For a>=2, split coefficients by p-adic exponent of index. At a p^a-th root xi, the terms of index divisible by p^a equal p^h H_m. The next layer equals p^(h+1) sum_(1<=j<=mp,p not dividing j) xi^(p^(a-1)j)/j. Its residual sum is m*sum_(r=1)^(p-1)1/r=0 since xi reduces to 1. Lower layers and the constant have valuation >=h+2. Therefore v_p(A(xi)-p^h H_m)>h+1. If v_p(H_m)<=1, all wild roots give the same valuation h+v_p(H_m), and the p^a-1 nonidentity roots contribute an even integer. Since a is odd, disc has odd valuation.

## Complete certificates

All relevant p-free m with positive H_m valuation occur in the full harmonic tree: H_(pa+r)=H_a/p+U(pa+r), with U integral and U(pa+r)=H_r mod p. Once a positive prefix has valuation <=0, its descendants cannot have positive valuation. Enumerate roots 1<=m<p with H_m=0 mod p and every child whose H_a/p+H_r=0 mod p; terminate at the empty generation. For H_m mod p^2, compute normalized p^h H_m modulo p^(h+2) via recursive splitting and finite geometric inverse expansion (bp+i)^(-1)=sum_j (-bp)^j i^(-j-1) mod p^K. The power sums follow by telescoping binomial expansions.

p, node count, levels:
103 63 13
107 3 2
151 7 3
179 3 2
89 7 3
113 3 2
149 3 2
157 3 2
193 3 2

No p-free node m=p mod4 has H_m mod p^2 in {0,-p}; this discharges both identity conditions and proves (B). No claim of general termination for arbitrary primes.

For (A), distinct p,q=3 mod4 have exactly one nonresidue orientation by reciprocity. In the p orientation use (B). In reverse orientation (q/p)=-1 a failure requires q|numerator(H_p), and q^2|numerator(H_p)+q denominator(H_p). The complete factorizations and Pocklington certificates are in the standalone checker. The only eligible reverse primes, one per p, are 140296767067462385248181758419325329763, 3110651, 3615743, and 5355107 respectively. Every one has a nonzero normalized congruence. The certificate proves primality recursively: for known factor F of N-1 with F^2>N, the supplied base forces every prime divisor l of N to have order divisible by F, hence l>=F+1>sqrt(N). Leaves use trial division.

For q=p use the second-band criterion: at a prime l in (n/3,n/2), n=p^2, l F_n reduces to X^l+X^(2l)/2. Frobenius permutes nontrivial n-th roots, so the resultant mod l is (2^n+1)/(3*2^(n-1)). Since n and the scaling denominator are squares, n(2^n+1)/3 a nonzero nonresidue mod l suffices. Witness l for p=103,107,151,179 respectively: 3539,3821,7603,10687. All verified by Euler's criterion. Therefore (A) holds without a bound on q, conditional only on the published general reduction.

## Verification and handoff

Equivalent local Python 3 + SymPy 1.14 discovery/checker executed: 95 complete harmonic tree nodes, 102 recursively checked distinct primes, four reverse-orientation congruences and four square witnesses. Replay 1.41 s / 128412 KiB peak RSS (includes SymPy import). The committed standard-library-only checker transcribes the exact certificate data; rerun on checkout. Initial 83 and 127 trees exceeded the scoped node cap, and several larger harmonic numerator factorizations were incomplete; no claims for those primes. No universal termination claim. No Lean/lake/elan installed, cache, standard tests and verifier NOT RUN. First formal goal: integral valuation of entire wild-fiber resultant in unramified tame field and even-order Frobenius orbit partition (shared #125/#123), then formalize harmonic tree exhaustion and Pocklington certificate. Commands:
    python3 Yamamura/Research/check_semiprime_order_extension.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obstacle: unrestricted odd square degrees and semiprimes where neither orientation has even order, as well as arbitrary harmonic exceptional primes. No fixed target, graph or route changes; no final theorem claimed.
