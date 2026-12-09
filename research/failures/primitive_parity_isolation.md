# Primitive parity isolation fails for general odd squares

Refs #1 and #53; target/exploration.

False auxiliary claim: for odd square n, p>n and v_p(Res(Phi_n,L F_n)) odd, the valuation of the full discriminant at p is odd.

Counterexample n=1089, p=2179. The valuations of the primitive norm and the order-33 norm are each 1; all other norm valuations are zero. The full discriminant has valuation 2. Two more counterexamples are n=42025,p=252151 and n=47961,p=95923.

The stationary evaluation proof and exact modular certificates are in research/strategies/split_prime_cyclotomic_collision.md and Yamamura/Research/split_prime_collision_certificate.py. Replay with Python 3.13.5/SymPy 1.14.0. These do not refute the restricted prime-power statement or the Yamamura conjecture. All three full discriminants have nonsquare normalized units at their respective primes. A proof must address cancellation or preserve unit squareclasses.
