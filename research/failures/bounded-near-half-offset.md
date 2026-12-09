# Fixed near-half offsets cannot cover odd squares

Ref #1, target (exploration). Claim rejected: a constant K suffices to find an odd prime p=(s²-k)/2 with 0<k<=K for every sufficiently large odd s, even if s is restricted to primes. See `../strategies/near-half-prime-witness.md` for proof: for composite roots use the product of primes q=3 mod 4 up to K; for prime roots use CRT with distinct primes q_k=1 mod 4k and Dirichlet. Along primorial roots the offset must exceed (1-o(1))*log(s²). This disproves bounded offsets, not variable offsets or Yamamura's conjecture. Lean not run.
