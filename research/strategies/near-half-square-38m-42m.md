# Near-half prime witnesses beyond 38 million odd roots

Role: refutation research; target/exploration, #1, #68, #151, #206. Scope comment 7541672580. Extended the original 40-million endpoint to 42,000,001 after the first run passed. This is new finite coverage relative to #206, not a proof of all odd squares.

## Criterion and exact scope

Let n=s^2 with odd s, p an odd prime in (n/3,n/2), and k=n-2p. Then p does not divide n, p>=5 in our range, k≡3 (mod 4), 3k<n. Conversely the scan's prime p=(n-k)/2 satisfies these hypotheses. Put G=F_n'=1+X+...+X^(n-1). The p-integral polynomial p F_n reduces modulo p to X^p+X^(2p)/2=(X(X+2)/2)^p. By multiplicativity of the monic resultant, Res(G,pF_n) reduces to 2^(-(n-1))G(-2), with G(-2)=(2^n+1)/3 since n is odd. Since n=1 mod 4, disc(F_n)=n p^(-(n-1)) Res(G,pF_n). All external factors other than G(-2) are rational or residue-field squares (n=s^2). Thus if 3(2^n+1) is a nonzero quadratic nonresidue mod p, the discriminant is nonsquare. Fermat gives 2^n=2^(k+2) mod p. This is the #68 criterion, with #151's general band bridge; no singular zero is counted. Published alternating containment is still needed for a Galois conclusion. 

Enumerate every odd s in 38,000,003..42,000,001, k=3,7,11,... until 3k>=n. For each prime candidate evaluate Euler's criterion with exact unsigned 128-bit modular multiplication. Prime candidates are below 2^64; use the established deterministic seven-base Miller–Rabin bound (Sinclair, 2011, https://miller-rabin.appspot.com/ ; Forišek–Jančina, section 2, https://ceur-ws.org/Vol-1326/020-Forisek.pdf ). This is an external finite computational primality bound, not a Lean proof. The implementation bounds s<=2e9, so n<=4e18, 3k and k+2 fit uint64. No 2-adic skip, fixed small-prime witness or assumed prime distribution.

## Replay

    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/near_half_square_38m_42m.cpp -o /tmp/near_half_square_scan
    /tmp/near_half_square_scan 38000003 40000001
    /tmp/near_half_square_scan 40000003 42000001

Local GCC 14.2.0. Results:

    roots=1000000 prime_trials=1994365 singular=0 misses=0 max_offset=1763 max_offset_root=39339769 max_offset_prime=773808712485799 max_trials=20 max_trials_root=39214235
    roots=1000000 prime_trials=1990160 singular=0 misses=0 max_offset=1883 max_offset_root=40108559 max_offset_prime=804348252527299 max_trials=25 max_trials_root=40448535

Elapsed 14.17s and 15.70s, peak RSS 1408 KiB each. Total 2,000,000 roots, 3,984,525 prime trials, zero misses or singular tested primes. Upper degree 1,764,000,084,000,001. The maximum offset observed is not a universal bound (see #87/#142).

Independent exact Python 3.13.5/SymPy 1.14.0 controls: 208 roots, using prevprime and direct exponent n (not k+2), and legendre_symbol. Replay:

    python3 Yamamura/Research/check_near_half_square_38m_42m.py

Extremal second-block witness s=40108559, n=1608696505056481, p=804348252527299, k=1883, residue 540334955174907; 25-prime trial extremum s=40448535, n=1636083983646225, p=818041991822267, k=1691, residue 687416952544350. 

## Remaining obligations and limitations

No local Lean/lake/elan, git ls-remote failed DNS (Could not resolve host: github.com). Lean/cache/repository tests/verifier NOT RUN. The committed sources were transcribed from the local run, not independently rebuilt from a fresh checkout. First formal goal: connect the short exponent equality and band-two nonresidue criterion to #151, then devise a kernel-replayable chunked primality/witness certificate. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No change to Target, Result, active route, or proof graph. Pointwise existence of a negative character in a variable band, or a complementary global obstruction, remains open. Finite evidence alone cannot resolve that obligation.
