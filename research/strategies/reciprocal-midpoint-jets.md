# Reflected highest-band jets and reciprocal midpoints

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7620173818)), #385/#440/#445/#647. Credit #440 for the highest-band deflation and the **same-digit** finite-dilogarithm defect. The new comparison is between opposite digits, works over every unramified residue extension, and yields a local square condition for the full reflected cell. It is not a universal highest-band selector.

## Reflection across the central digit

Take \(p\) odd, \(e\ge2\), \(p\nmid n\), and \((p-1)p^e\le n<p^{e+1}\). Put \(r=\lfloor n/p^{e-1}\rfloor-p(p-1)\), \(0\le r\le p-1\), and write \(r^\ast=p-1-r\). Write \(h_j(X)=\sum_{i=1}^j X^i/i\), \(h=h_{p-1}\), and \(d(X)=\sum_{i=1}^{p-1}X^i/i^2\). Let \(\alpha\ne1\) be a root of \(\bar h\) in some finite field, \(\zeta\) its Teichmüller lift, and \(y=\sigma^{-1}\alpha\) the inverse Frobenius. For odd-square \(n\) an active \(\alpha\) has odd multiplicative order dividing \(n\).

Let \(A(\alpha)=h(\zeta)/p\bmod p\), and let \(J_r(\alpha)\) be the normalized first digit of \(p^e F_n(\zeta)\) after removing \(\sigma^e\), i.e. divide the twisted evaluation by \(p\) and reduce. Splitting the contribution of denominator valuation \(e-1\) into \(p\)-blocks gives
\[
 J_r(\alpha)=A(\alpha)+\alpha^{p-1}h_r(y).
\]
The complete blocks contribute multiplicative translates of \(h(y)=0\), and the constant term contributes zero after division and reduction because \(e\ge2\). The inverse-Frobenius twist is necessary for nonsplit roots.

Define
\[
 M_r(\alpha)=\alpha^{1-p}J_r(\alpha),\qquad
 K(\alpha)=(1+\alpha^{1-p})A(\alpha)+d(\alpha).
\]
Reversing \(i\mapsto p-i\) modulo \(p^2\) gives
\(A(\alpha^{-1})=-\alpha^{-p}(A(\alpha)+d(\alpha))\);
modulo \(p\) it also gives \(d(\alpha^{-1})=\alpha^{-p}d(\alpha)\) and
\(h_{r^\ast}(y)=y^p h_r(y^{-1})\). Hence
\[
 \alpha M_r(\alpha^{-1})-M_{r^\ast}(\alpha)=-K(\alpha),
 \qquad K(\alpha^{-1})=-\alpha^{-1}K(\alpha).
\]
In particular, if \(K\ne0\), an inverse pair of entries at reflected digits cannot both vanish.

## An exact full square criterion at the reflected cell

Suppose an odd-square highest-band degree is tame, with Frobenius- and inversion-stable marked root set \(U\) (exactly the roots common to \(\bar h\) and \(S_n=(X^n-1)/(X-1)\)). If **all** \(M_{r^\ast}(\alpha)\) vanish at the hypothetical reflected digit for this same marked set and every \(K(\alpha)\ne0\) on \(U\), then at the actual digit \(r\) the discriminant is locally square. This implication does not require the reflected digit itself to be attained by an odd square, but does require its equations for the entire actual \(U\).

Indeed, substitution at \(\alpha^{-1}\) yields \(M_r(\alpha)=K(\alpha)\), so every active valuation is one for the normalized evaluations and their total is \(|U|\), even. The product of the factors \(\alpha^{p-1}\) is 1. Write \(T(X)=\prod_{\alpha\in U}(X-\alpha)\). The regular complementary unit has class \([T(1)]\) by #440: \(\bar h\) is anti-reciprocal after removing \(X\), and has the form \(cX^{(p-1)/2}(X-1)D(X+X^{-1})\). On the complement the scalar appears to even degree, the powers of roots multiply to 1, and the trace term is a square; the remaining \(X-1\) product equals \(S_n(1)/T(1)=n/T(1)\) with \(n\) square. Now \(K(\alpha)/(1-\alpha)\) is invariant under inversion. Its product over unordered inverse pairs is a base-field element by Frobenius. Thus \(\prod K(\alpha)\) is \(T(1)\) times a square and the complementary factor cancels it. The rational discriminant differs from the normalized resultant by a rational square at odd-square degrees, since \(F_n'=S_n\), \(n\equiv1\bmod4\), and both \(n\) and \(p^{e(n-1)}\) are squares.

## Midpoint inside a self-reciprocal orbit

Let a marked orbit have degree \(2f\) and \(\alpha^{-1}=\tau(\alpha)\), where \(\tau\) is the involution over \(\mathbb F_Q\), \(Q=p^f\). Take the odd-order square root \(\beta\) of \(\alpha\), satisfying \(\tau(\beta)=1/\beta\). At \(r=(p-1)/2\), write \(w=M_r/\beta=t+u\), where
\[
 t=(w+\tau(w))/2\in\mathbb F_Q,\qquad u=K/(2\beta),\quad \tau(u)=-u .
\]
Since the normalization has relative norm 1,
\[
 N_{\mathbb F_{Q^2}/\mathbb F_Q}(J_r)=t^2-u^2 .
\]
If \(K=0\), every nonzero midpoint jet from this orbit has square norm. If \(K\ne0\), \(u^2\) is nonsquare in \(\mathbb F_Q\); in particular the midpoint jet cannot be deeper than valuation one. For a **freely varying** \(t\in\mathbb F_Q\) exactly \((Q+1)/2\) of these norms are nonsquare: factor \(t^2-v^2=u^2\) and count the \(Q-1\) ordered pairs of nonzero factors with product \(u^2\). The actual \(t\) is determined by the polynomial and need not be free.

## Exact data and remaining obligation

The exact checker covers all odd-order factors of the full finite logarithm for \(5\le p<500\). It tests 46,778 reflected-digit identities and 72 self-reciprocal factors, all with nonzero \(K\) in this range. The Frobenius-stable nonzero-defect product is checked directly, without asserting an actual degree meets the simultaneous reflected-vanishing hypothesis. For nine strict-Q3 midpoint anchors the checker independently evaluates the original denominator strata and the whole complementary resultant. Among them:
- \(p=71,\ s=15148328497\): full normalized valuation 4, unit 46 (nonsquare).
- \(p=97,\ s=910301\): full normalized valuation 2, unit 50 (square).
- \(p=137,\ s=30041565\): full normalized valuation 2, unit 41 (nonsquare).

These midpoint signs persist under \(s\mapsto s p^a+2L\) with \(L\) a multiple of the orders of all nonidentity harmonic roots and of \(p-1\), coprime to \(p\), and \(a\) a multiple of \(\operatorname{ord}_L(p)\). This keeps \(s\) odd and preserves the marked set; for large \(a\) it preserves the interior midpoint cell, and irrational dyadic rotation returns infinitely often to strict Q3. This does not make a fixed \(p\) universal.

Replay:
    
    python3 Yamamura/Research/check_reciprocal_midpoint_jet.py
    python3 scripts/verify.py

Lean verifies scalar algebra bridges; norm/trace identification, the Frobenius product, and the factor count are written proofs. The remaining pointwise obstacle is to find a useful prime and band for each prescribed root rather than assuming a highest-band cell is available.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.ReciprocalMidpointJet` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.ReciprocalMidpointJet` compiles under Lean 4.36 and is kernel-checked: normalized norm invariance, the midpoint trace-coordinate identity, factor parametrization of the hyperbola, reciprocal shadow-pair invariance and the square shadow product. Registered as graph node `reciprocal-midpoint-jet-input`. The reciprocal midpoint jet depth computation remains unformalized.
