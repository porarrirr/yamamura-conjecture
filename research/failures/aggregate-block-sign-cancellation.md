# Nonzero support blocks can cancel even with the sharp aggregate cutoff

Refs #1 (target/exploration), #234/#255/#256/#294/#306 and [aggregate endpoint theorem](../strategies/square-exponent-aggregate-character-cut.md).

Rejected auxiliary implication: for a hard-quarter odd composite square, a nonsingular Band-2 character row with one negative full support block, and all mixed support blocks neutral, necessarily certifies the full actual product is nonsquare at that prime.

Exact counterexample: n=651^2=423801, s=3*7*31, p=11, r=ord_11(-2)=5. We have 393216=(3/2)2^18 <= n < (7/4)2^18=458752 and 322102=2*11^5 <= n < 3*11^5=483153. Neither 11 nor 5 divides n. All actual R_d are 11-units by the Band-2 bridge. The square exponent endpoints modulo 5 are (4,4,1), and the full singleton support blocks for 3 and 7 have negative character. The 31-block and every mixed support block have positive character: Delta_1=0 and Delta_(-1)f=1, so another difference kills it. The total character is zero, hence P_n is a square in Q_11. This does not assert P_n is a rational square or rule out another witness prime.

Reproduction: exact integer comparisons and F_11 character checks in hosted V8, including all seven nonempty support masks in order 1,...,7: [1,1,0,0,0,0,0]. Equivalently compute pow(-2,x,11), normalize by (-3)^(-1)=7, and use the fifth power to get the character bit for x in (Z/5Z)^*. Use the endpoint formula or expand the character sum over the 26 actual factors. No full integer resultant was computed. The exact symbolic bridge identifies these bits with the actual factors.

The prior full-row Band-2 criterion is unchanged: the endpoint identity cannot supply the missing universal witness by itself. Further work must control detector selection or another local/global coordinate; nonzero block signs alone do not suffice.