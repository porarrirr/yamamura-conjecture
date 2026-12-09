# Exact critical depths do not determine the normalized local unit

Refs #1 (target, exploration), #236/#288 (two local bits), #455 (depth
spectrum), #459 (large norm sectors). This excludes a proposed structural
shortcut, not a claim about the actual fixed harmonic polynomial alone.

**Disproved auxiliary claim.** At an above-degree prime, for polynomials
with the same derivative as the truncated logarithm and the same residue
polynomial, the labeled depths of all critical values determine the
quadratic character of the normalized discriminant unit. Even a single
split critical center of exact depth two would suffice for this shortcut.

At \(n=25,p=751\), take the polynomials \(F_{25}+77645139\) and
\(F_{25}+78773141\). Their derivatives and reductions modulo 751 are
identical to those of \(F_{25}\). There is just one linear double root
in the reduction, and the sole positive critical depth is exactly 2
in both cases. Thus their entire derivative Newton slopes agree
(two roots of valuation 1 and the remainder of valuation 0).
Their normalized local units have opposite nonzero quadratic characters.
The local failure occurs entirely on the depth-two pair, not in the
complement.

Reproduce by running python3 Yamamura/Research/check_labeled_derivative_faces.py.
The checker reconstructs the labels from a derivative pencil, evaluates at
an independent unramified lift, and compares with an exact integer resultant.
These perturbations do not alter the fixed target and do not refute
nonsquareness for \(F_n\). A successful universal argument needs arithmetic
specific to the actual harmonic coefficients or another prime witness.
