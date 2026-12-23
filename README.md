# Homoclinic Orbits in Seven Quadratic Mass-Action Reaction Networks

**Xiuzhi Yang · Preprint**

[Read the paper (PDF)](seven_networks_homoclinic_global.pdf) · [LaTeX source](seven_networks_homoclinic_global.tex)

This preprint gives an affirmative answer for each of the seven networks in [Banaji, Boros and Hofbauer (2024), Remark 34(f)](https://doi.org/10.1007/s11071-024-10068-1). Each network admits finite, strictly positive rate constants for which a saddle homoclinic orbit lies entirely in the positive concentration quadrant (Theorem 2.1 and Corollary 3.1).

Theorem 5.1 also gives a unique transverse homoclinic parameter at each admissible fixed shape, and classifies positive periodic and homoclinic orbits over the full positive rate space. It does not classify the behavior of all other trajectories.

ChatGPT was used to assist with the mathematical derivations. This preprint has not undergone peer review. The included SymPy scripts check exact algebraic identities, not the analytic or topological proof.

## Reproduce

Requires Python 3 and SymPy 1.14.0. Run the two verification scripts from the repository root:

```sh
python3 verify_strengthened.py
python3 verify_global_rotation.py
```

To rebuild the PDF, run `pdflatex -interaction=nonstopmode -halt-on-error seven_networks_homoclinic_global.tex` twice. The four included LaTeX sections must remain next to the main source.

## Lean formalization

The [Lean project](lean/README.md) formalizes the original Remark 34(f) existence question for all seven networks, including a positive saddle homoclinic orbit at a periodic-family endpoint. This does not yet formalize the manuscript's stronger uniqueness, transversality, and full classification claims. See the exact theorem in [Final.lean](lean/Final.lean) and the [reproduction audit](lean/verify-clean.log).
