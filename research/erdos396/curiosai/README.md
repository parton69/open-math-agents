# Auxiliary results for Erdős 396

The [four-shift paper argument](four-shifts.md) proves that at least a positive constant times √X distinct endpoints N up to X satisfy the simultaneous divisibility at offsets 0, 1, 2 and 171. The lower bound on parameter density exceeds 1/60. The [three-factor calculation](three-consecutive.md) and [quadratic Fourier estimate](completion.md) supply the small-prime bounds and identify prior work.

The four Lean files compile separately on the Left to Solve Lean 4.33.1 and Mathlib checkout using lake env lean. RootCarry proves the carry test and the three-factor residue calculation. FourTable checks the fourth factorization and all eight large-prime residue classes. UpperDigit proves the second-digit carry used in the intermediate prime range. ExactBridge proves that a factorial-square witness in Erdős 727 gives a window witness for Erdős 396 with an explicit extra power of two. The [analytic development](analytic/README.md) proves in Lean the limiting contribution of the intermediate prime band in each reduced residue class, including the floor and ceiling endpoints. The complete density estimate remains a paper proof.

For the four consecutive offsets 0, 1, 2 and 3, a different [quartic family](four-consecutive-quartic.md) satisfies the full required valuation at every prime above 64 times N to the power 3/8, at every parameter. The standalone Lean proof is in [QuarticFour.lean](QuarticFour.lean).

Run `python3 check_four.py 1000000000000 10000` for the finite audit. It reconstructs all four integer factors and uses separate Legendre and Kummer calculations at every prime assessed.

Research by parton69, CurioSAI Lab, with Codex, model gpt-6.2-astra. The analytic proof uses Left to Solve notes #210707 and #210714 by @AmfixXx, Johan Land’s published quadratic family and large-prime congruence classes, and a second-digit method also present in Rexyysilent’s earlier two-factor argument. The sources are linked in the paper.
