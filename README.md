# Hecke-Separated Double Spectral Large Sieve for Prime-Twisted Kloosterman Fractions and the Twisted Second Moment of Dirichlet $L$-Functions up to $q^{1081/2112}$

**Author:** Leonardo Arzeno ([ORCID: 0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))  
**Version:** `v1.0.0` (December 22, 2026)  
**Preprint:** [`paper/hecke_double_ls_dirichlet_L.pdf`](paper/hecke_double_ls_dirichlet_L.pdf) (LaTeX source [`paper/hecke_double_ls_dirichlet_L.tex`](paper/hecke_double_ls_dirichlet_L.tex))  
**Companion paper:** [`doi:10.5281/zenodo.25537215`](https://doi.org/10.5281/zenodo.25537215)  
**MSC 2020:** Primary 11M06, 11L05; Secondary 11F72, 11F25

Self-contained manuscript, independent Python LP/stationary-phase verification suite, and Lean 4 formalization improving the length $q^\kappa$ of an arbitrary Dirichlet polynomial $A(\chi)$ in the asymptotic twisted second moment of primitive Dirichlet $L$-functions modulo a large prime $q$ from $\kappa < 51/101 \approx 0.504950$ (Bui–Pratt–Robles–Zaharescu, *Adv. Math.* 2020) to:

- **$\kappa < \frac{1081}{2112} = \frac{1}{2} + \frac{25}{2112} \approx 0.511837$** unconditionally ($\theta = 7/64$, Kim–Sarnak) — more than doubling the breach past $1/2$ (`2.39×`);
- **$\kappa < \frac{17}{33} = \frac{1}{2} + \frac{1}{66} \approx 0.515152$** under the Ramanujan–Petersson conjecture ($\theta = 0$).

## Repository Structure

- `paper/hecke_double_ls_dirichlet_L.tex` & `paper/hecke_double_ls_dirichlet_L.pdf`: Complete self-contained `amsart` manuscript.
- `scripts/verify_hecke_double_ls.py` & `scripts/verify_hecke_double_ls_output.txt`: Exact rational arithmetic, non-generic block LP dominance, exact LP verification over all 12 sub-polytopes of the BPRZ 4D region $\mathcal{A}_3$, and numerical stationary-phase check of the $L^1$-Mellin bound.
- `lean/HeckeDoubleLargeSieveDirichletL.lean` & `lean/HeckeDoubleLargeSieveDirichletL_compile.log`: Lean 4 (`v4.36.0` + Mathlib, zero `sorry`, standard axioms only) certification of all rational exponents, non-generic block LPs, and global 4D $\mathcal{A}_3$ error-term inequalities.

## Reproducing All Verification Checks

```bash
# 1. Python rational/LP/Mellin verification suite:
python scripts/verify_hecke_double_ls.py

# 2. Lean 4 formalization (Lean v4.36.0 + Mathlib):
lake env lean lean/HeckeDoubleLargeSieveDirichletL.lean

# 3. Compile manuscript PDF:
pdflatex paper/hecke_double_ls_dirichlet_L.tex
pdflatex paper/hecke_double_ls_dirichlet_L.tex
```

## License

Code: MIT License. Manuscript/PDF: CC BY 4.0.
