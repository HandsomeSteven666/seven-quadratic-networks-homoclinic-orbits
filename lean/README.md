# Seven quadratic mass-action networks: a Lean formalization

This is an AI-assisted formalization supporting the manuscript by Xiuzhi Yang in the parent repository. It addresses the positive-quadrant homoclinic bifurcation existence problem posed in Remark 34(f) of M. Banaji, B. Boros and J. Hofbauer (2024), [DOI: 10.1007/s11071-024-10068-1](https://doi.org/10.1007/s11071-024-10068-1).

## Main formal statement

See `Final.lean`, theorem `SevenHomoclinic.remark34f`. The seven reaction networks share
`2X → 3X`, `X + Y → bY`, `Y → 0`, and `2Y → cX + dY`.
The stoichiometries are checked in `OriginalNetwork.lean`.

| Network | b | c | d | q |
|---|---:|---:|---:|---:|
| 1 | 2 | 2 | 0 | 1 |
| 2 | 2 | 3 | 0 | 3/2 |
| 3 | 2 | 2 | 1 | 2 |
| 4 | 3 | 1 | 0 | 1 |
| 5 | 3 | 2 | 0 | 2 |
| 6 | 3 | 3 | 0 | 3 |
| 7 | 3 | 2 | 1 | 4 |

Write r = b−1, s = 2−d and q = rc/s. The actual mass-action equations are

    x' = k1 x² − k2 xy + c k4 y²,
    y' = r k2 xy − k3 y − s k4 y².

For each network the theorem establishes a real h with

    1 < h ≤ (sqrt(3q) + sqrt(3q−1))²,

in the positive rate family k1 = 2rh/(3q), k2 = k3 = 1, k4 = 1/(3sh).
Every smaller parameter strictly between 1 and h admits a nonconstant positive periodic orbit. At h there is no positive nonconstant periodic orbit, and there exists a nonconstant solution on all real time, positive in both coordinates, converging to the same positive saddle as time tends to either infinity. The equilibrium equations and negative determinant of the physical Jacobian are explicitly checked; the saddle has real eigenvalues of opposite signs.

The homoclinic orbit is an actual differentiable solution of the physical differential equations, not a symbolic phase-plane identity or numerical trajectory. The proof includes local periodic-orbit creation, continuation, and saddle termination, with the return-map and nested-curve comparisons proved in Lean. No external dynamical-systems theorem is introduced as an extra axiom.

## Reproduction

Pinned toolchain: Lean **4.19.0**, Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0). With Elan installed:

    lake exe cache get
    lake build
    lake env lean AuditFinal.lean

Alternatively run `bash verify.sh` after fetching the Mathlib cache. The included `verify-clean.log` records a fresh compilation of all selected project source modules and the final theorem/axiom audit. The only axioms appearing in the final proof are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. There are no proof placeholders or project-defined axioms. Compatibility with newer Lean versions is not asserted.

## Scope

The formalized result is the original homoclinic existence and periodic-family endpoint question for all seven networks in the indicated rate family. This formalization does not establish every strengthened claim in the companion manuscript: in particular, it makes no assertion of uniqueness of the homoclinic parameter in general, transversality of the bifurcation, analytic parameter dependence, or a complete classification of all dynamics. The formal theorem and its definitions determine the exact scope. The manuscript and formalization have not undergone independent peer review.
