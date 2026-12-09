# The blanket 257-adic odd-orbit exclusion fails at leading digit 86

Refs #1 (target, exploration), #145. Exact auxiliary claim rejected: for every 1<=b<257, every nonidentity odd-order root of H_b(X)=sum_(j=1)^b X^j/j over F_257 has even Frobenius degree.

At b=86 the polynomial H_b(X)/X has the following monic irreducible factor of degree 27, listed by descending coefficients:
    [1,173,201,177,182,241,235,173,193,247,183,89,242,158,105,135,36,235,251,154,43,208,200,168,251,30,91,256]
The constant coefficient is -1, so the norm of each root to F_257 is 1. Since 27 is odd, the norm exponent is odd, and each root has odd order. Equivalently X^((257^27-1)/256)=1 modulo the factor. Irreducibility and divisibility are verified by the exact checker in #145 (Python, SymPy 1.14.0):
    python3 Yamamura/Research/check_odd_orbit_harmonic_211_389.py

The factor cannot have any root in F_(257^9); consequently the obstruction does not occur for a tame m-th root if gcd(m,257^18+257^9+1)=1. The failed claim is only the blanket exclusion of odd singular orbits, NOT Yamamura's conjecture and NOT the oddness of the discriminant valuation in this band. No data beyond b=96 are asserted. Lean not run. First unresolved goal: determine the valuations of the odd-degree singular fiber when its root order divides m.
