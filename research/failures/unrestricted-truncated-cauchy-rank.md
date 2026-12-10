# Truncating the last Cauchy column can destroy full rank at a prime above the digit

Refs #1, #167, and [the repaired geometric certificate](../strategies/truncated-cauchy-leading-band.md).

The auxiliary claim that the row matrix in (1) has full column rank whenever \(q+1\le t\) and \(p>b\) is false. At \(t=5,b=22,p=61\), truncate the fifth column below the second row. The square matrix has rank 4 over \(\mathbb F_{61}\), even though every included denominator is a unit. The defect occurs in an actual strict-Q3 band with conductor 25 and relative degree five; it is not a counterexample to the Yamamura conjecture or to the earlier Cauchy bound for \(f\ge2\).

The omitted entries are structural zeros, not values of the ordinary Cauchy last column. One cannot apply the usual Cauchy determinant to this matrix. The geometric relation on the kernel vector is the independent condition that repairs the test in this example.

Replay: run the Python checker in the linked strategy. Both modular elimination and the independent division of the leading band polynomial are included.
