# Primitive inversion candidate pool is not pointwise admissible

Refs #1 (target), #151, research/strategies/primitive-inversion-arbitrary-shifts.md. Exact refuted auxiliary claim: every hard-quarter odd square n has a prime p of order 2q^a for 2 with q>=5 prime, a>=2, n=±k mod q^a, k>=3, q=-1 mod lcm(k,2), and 2p^e<=n<3p^e for some e>=1.

Take n=841=29^2, Q=512, 768<=841<896. Necessarily d=q^a<=floor((841-2)/4)=209 because p>=2d+1 and p<=n/2. Hence q is 5,7,11,13, with finitely many d. The compatible triples (q,d,k) are exactly (7,49,8) and (11,121,6). For d=49 the only prime p<=420 congruent 1 mod 98 is 197, whose order of 2 is 196, not 98 (2^98=-1 mod 197). For d=121 the only possible integer 243 is composite. Thus no admissible prime even without checking the negative character.

Exact replay: python3 Yamamura/Research/check_primitive_inversion.py (Python 3.13.5, SymPy 1.14.0). This is not a counterexample to Yamamura or to unrestricted Band 2. The route can still certify particular n and infinite families; new index constructions or different local bands remain needed. No graph status changes.
