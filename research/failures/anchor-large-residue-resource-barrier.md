# Large order-three anchor cuts did not finish in the available environment

Scope: [PR #853](https://github.com/porarrirr/yamamura-conjecture/pull/853), following
[#849](https://github.com/porarrirr/yamamura-conjecture/pull/849).
These are resource observations, not counterexamples to the algebraic cut
or evidence of any additional collision prime.

At actual degree 231² and the 153943-bit order-three modulus, the native
generic half-GCD prototype reached degree 4620 against degree 4619 for
conductor 5929, then its process was killed (exit 137) before printing a
Bézout certificate. One separate direct conductor-53361 run finished
folding the sections but was killed after 306 seconds (also exit 137),
without finishing a cubic branch. The optional degree-half replay at
5929 lost its executor before a certificate could be retrieved. A
memory-capped run of the degree-half real-first method at 53361 likewise
aborted (exit 134); its terminating diagnostic was not recoverable after
the executor changed. In particular, the last two failures cannot be
ascribed to one specific arithmetic routine. Some test processes ran
concurrently, so these results are not lower bounds on the memory
required by an isolated run.

The last two replay commands were:

```sh
python3 Yamamura/Research/check_anchor_bezout_cross_cut.py --real --targets 5929
(ulimit -v 3355443; python3 Yamamura/Research/check_anchor_bezout_cross_cut.py --real-first --joint-orientations --targets 53361)
```

The complete 1089 cross cut and all smaller checks in the strategy note
are unaffected. No conclusion for an order-three cross cut at 5929 or
53361, or for any internal collision, follows from these failures. A
future engineering run should isolate the workload, record checkpoints
for the cubic or real-coordinate polynomials separately, and measure
both conversion and half-GCD peak use before repeating a full run. A
mathematical alternative needs to narrow the candidate collision support
without computing every large modular norm. The final simultaneous
local-square and Hasse-sign exclusion remains unproved.
