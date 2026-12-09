# Mixed repeated shift-ten candidates need not enter band two

Refs #1, #151, #186, #198, research/strategies/shift-ten-mixed-order-differences.md.

Rejected auxiliary claim: every odd square n in the hard dyadic third quarter with a mixed repeated divisor r of n-10 supported on exactly two primes 3 or 7 mod10 and with negative primitive shift-ten Jacobi sign admits such an r with a primitive negative-character prime p and 2p^e<=n<3p^e.

Counterexample n=629^2=395641; Q=262144, 3Q<=2n and 4n<7Q. n-10=3^3*14653, 14653 prime and 3 mod10. The only mixed repeated divisors are 131877 and 395631. At both the raw sign is -1 and the nonprimitive correction is absent (ord_14653(-2)=14652). However exact order r implies 2r|p-1 since r odd, so p>=2r+1>n/2. Thus no exponent is admissible. This excludes just this restricted route, not the target or other bands. Replay: python3 Yamamura/Research/check_shift_ten_mixed_orders.py.
