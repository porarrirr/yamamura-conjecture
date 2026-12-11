# Inverse-order primes do not always land in Band 2

Refs #1 and the [atom selector](../strategies/inverse-order-atoms.md). Rejected auxiliary claim: for every strict-Q3 odd square \(n=s^2\) there is a prime \(p>3,\ p\equiv3\bmod8\) with \(d=\operatorname{ord}_p(-2)\mid(n+1)/2\) and \(2p^e\le n<3p^e\) for some \(e\ge1\). This refutes only that selector, not discriminant nonsquareness.

Write \(M=(n+1)/2=dr\). We have \(d\ne1\) since \(p>3\); all prime factors of \(M\) are \(1\bmod4\), giving \(d\ge5,\ d\equiv1\bmod4\). Since \(d\) is odd and divides \(p-1\), write \(p=2dk+1\), so \(k\equiv1\bmod4\).

At depth one the exact band condition is \(2k<r\le3k\): \(2p\le n\) becomes \(2d(r-2k)\ge3\), and \(n<3p\) becomes \(2d(r-3k)<4\). For \(d\ge5\) both equivalences follow by integrality. None of \(r=1,5,17\) contains a \(k\equiv1\bmod4\) in \([r/3,r/2)\). For \(e\ge2\), \(n\ge2p^e\ge2(2d+1)^2\) would require \(r>4d+4\), so \(1,5,17\) are impossible at all depths. Among cofactors supported on \(1\bmod4\) primes these are the only ones excluded by the depth-one interval and congruence alone: below 25 the fourth possibility is 13, which admits \(k=5\); for \(r\ge25\) the interval has length \(>4\). Admissibility does not imply an actual prime factor.

If \(M\) is prime, \(d=M\) is the only possible order \(>1\) and \(p\ge2M+1=n+2\). If \(M=25\), cofactors 5 and 1 exhaust the options. Explicit strict-Q3 misses are \(n=25,49,841,3481,6241\). The Python replay confirms the cofactors and exhausts all \(p\equiv3\bmod8,\ 3<p\le n/2\) and all depths at the five degrees.

## Even a bounded cofactor cannot give a universal route

In every sufficiently large strict-Q3 block \(k\), there is an odd composite root \(s\) such that every prime factor of \(M\) exceeds \(y=\lfloor k/16\rfloor\). Require \(s\) to be an odd multiple of \(P_{\rm odd}(y)=\prod_{3\le q\le y,\ q\ {\rm prime}}q\); no such \(q\) can divide \((s^2+1)/2\). The root interval has length \((\sqrt{7/4}-\sqrt{3/2})2^{k/2}\), while the congruence step is \(2P_{\rm odd}(y)\le2^{1+4y}\). For the latter bound, the product of primes in \((2^{j-1},2^j]\) divides \(\binom{2^j}{2^{j-1}}\le2^{2^j}\); sum the powers of two up to the next dyadic bound for \(y\). For large \(k\) this gives a composite root in the interval. Any aligned inverse selector at that root has \(r\ne1\) and therefore \(r>y\). This does not claim there are no inverse witnesses at these rough degrees; it rules out restricting the cofactor to any bounded set.

Next pointwise obligation: find a selector that works on the excluded orders/cofactors, not more factorizations of the same inverse atoms.
