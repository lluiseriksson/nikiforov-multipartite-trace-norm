# Maximal Trace and Schatten Norms of Tripartite and r-Partite Matrices and Graphs

Author: Lluis Eriksson

Companion verification and formalization repository for the paper *"Maximal Trace and Schatten Norms of Tripartite and r-Partite Matrices and Graphs"*, resolving Nikiforov (2015) Problem 13 / Nikiforov (2016) Problem 2.19 (`c_3 = h_3 = r_3 = s_3 = sqrt(2/3)`), determining `c_r = h_r = sqrt(1 - 1/r)` for all `r >= 2`, resolving tripartite simple graph energy and Schatten `p`-norms (`1 <= p < 2`), establishing the Monomial-Hadamard Lift and Anticommuting-Diagonal (Golden) Doubling + Pauli Disjoint-Support constructions across all four residue classes modulo 4 (including Belevitch-impossible non-conference orders `r = 34, 130, 2050, ...`), and proving exact finite-order obstructions (`n_min(3) = 6`, general real parity obstructions, and impossibility of `S_4(8)`).

## Verification Layers

1. **Exact Zero-Float Verifier** (`verify/verify_zero_float.py`): Pure exact integer and cyclotomic polynomial arithmetic (`AST = (0, 0, 0)`).
2. **High-Precision Numerical Audit** (`verify/hp_check.py`): 55-digit `mpmath` eigenvalue and Schatten `p`-norm checks (`tol = 1e-45`).
3. **Adversarial Test Suite** (`tests/test_verify.py`): `pytest -W error` covering all theorems and negative controls.
4. **Lean 4.36.0 `Init`-Only Formalization** (`lean/`): Built with `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, all 22 audited theorems strictly within `{propext, Quot.sound}`.
5. **Manuscript** (`paper/main.tex`): Clean `pdflatex` build with zero warnings, overfull, or underfull boxes.

## Reproducing All Checks

```bash
python3 verify/verify_zero_float.py
python3 verify/hp_check.py
pytest -W error -v tests/test_verify.py
(cd lean && lake build && lake env lean MultipartiteTraceNorm/AuditAxioms.lean)
(cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex)
```
