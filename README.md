# The equitable list coloring conjecture of Kostochka, Pelsmajer and West

**[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)**  
Version 1.2.0 · December 14, 2026 · [Release v1.2.0](https://github.com/zxcipo753/kostochka-pelsmajer-west-equitable-list-coloring/releases/tag/v1.2.0) · [Zenodo concept DOI 10.5281/zenodo.25108240](https://doi.org/10.5281/zenodo.25108240) · [Manuscript](main.pdf) · [LaTeX source](main.tex) · [Lean 4 formalization](lean/) · [Supplementary checks](check_counts.py)

> **100% Full-Paper Zero-Hypothesis Quadruple-Kernel Lean 4 + Rust `nanoda_bin` Verified (`PASS`):** Complete line-for-line formalization of the **Kostochka–Pelsmajer–West equitable list coloring conjecture** for all maximum degrees and all orders, together with every supporting lemma, theorem, and explicit obstruction in the 25-page manuscript, in Lean 4.35.0 + Mathlib under [`lean/`](lean/) (`50` files, `7,835` lines, `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`, `0 unsafe`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `19/19` audited targets including `9` headline theorems, `9` native Mathlib `rfl` specification gates, and `KPW2003.Audit.verified_bundle`; verified via `lake --wfail build` with `0` errors and `0` warnings, export replay in `leanchecker` and `leanchecker-paranoid`, and independent typechecking of all `13,738` exported declarations (`8,494` theorems) in the Rust kernel `nanoda_bin` with `0` errors).

For every finite simple graph $G$ and every integer $k > \Delta(G)$, any assignment of at least $k$ colors to each vertex admits a proper coloring from the lists in which each color occurs at most $\lceil |V(G)|/k \rceil$ times.

The 25-page [manuscript](main.pdf) contains the complete self-contained proof, three diagrams, two obstructions to the three-path configuration, and self-contained proofs of Hall's marriage theorem and the Hajnal–Szemerédi theorem. The [LaTeX source](main.tex) includes all figures and the bibliography.

## Lean 4 formalization and verification

Every theorem, lemma, and explicit obstruction in the manuscript is formalized end to end without external mathematical hypotheses in **Lean 4 (`leanprover/lean4:v4.35.0`)** with Mathlib (`rev 56a00585`) under [`lean/`](lean/) (`50` `.lean` files: `49` modules in `lean/KPW2003/` plus root `lean/KPW2003.lean`, `7,835` total lines). A static scan via [`lean/check_lean.py`](lean/check_lean.py) finds `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `sorryAx`, `unsafe`, `implemented_by`, `extern`, or linter-suppression options.

| Declaration | Role | Source | Axioms |
| --- | --- | --- | --- |
| `KPW2003.kpw_equitable_list_coloring` | Main Theorem (KPW conjecture for all $r \ge 0$, $k \ge r+1$, all finite simple graphs) | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.small_capacities_theorem` | Lemma 1.1 (small capacities, $n \le 2k$) | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.weighted_partial_cover_bound` | Section 3 Eq. (7) weighted partial-cover bound and Lemma 3.2 matching | [Main.lean](lean/KPW2003/Main.lean) / [WeightedCover.lean](lean/KPW2003/WeightedCover.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.dominator_forest_theorem` | Lemma 4.1(1) unique dominator forest theorem | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.prefix_tail_decomposition_theorem` | Lemma 5.2 matching deficiency and prefix–tail decomposition over $\mathbb{Q}$ | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.unified_shortfall_closure` | Section 6.3 unified shortfall closure and manuscript coloring assembly | [Main.lean](lean/KPW2003/Main.lean) / [UnifiedShortfall.lean](lean/KPW2003/UnifiedShortfall.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.section7_obstructions` | Section 7 three-path and path-independent incidence obstructions | [Main.lean](lean/KPW2003/Main.lean) / [Section7Obstructions.lean](lean/KPW2003/Section7Obstructions.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.hall_marriage_theorem` | Theorem A.1 (Hall's marriage theorem) | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.hajnal_szemeredi_theorem` | Theorem A.2 (Hajnal–Szemerédi theorem) | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.Audit.spec_gate_*` (`9` theorems) | Definitional `rfl` specification gates equating each headline statement directly to expanded native Mathlib types | [Audit.lean](lean/KPW2003/Audit.lean) / [SpecGates.lean](lean/KPW2003/SpecGates.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.Audit.verified_bundle` | Conjunction of all nine verified headline specifications | [Audit.lean](lean/KPW2003/Audit.lean) | `propext`, `Classical.choice`, `Quot.sound` |

All `19` exported targets pass build, export replay, and independent Rust kernel checking ([`lean/lean_audit_report.json`](lean/lean_audit_report.json), [`lean/axioms_report.txt`](lean/axioms_report.txt), [`lean/nanoda_report.txt`](lean/nanoda_report.txt), [`lean/leanchecker_report.txt`](lean/leanchecker_report.txt), [`lean/leanchecker_paranoid_report.txt`](lean/leanchecker_paranoid_report.txt)):

| Checker | Scope | Result |
| --- | --- | --- |
| Lean 4.35.0 (`cd lean && lake --wfail build KPW2003`) | All `50` Lean files (`7,835` lines) | PASS (`5.7s`; `0` errors, `0` warnings) |
| `leanchecker --from-export` | All `13,738` exported declarations (`19` targets) | PASS (`14.9s`; `Lean default kernel accepts the solution`) |
| `leanchecker-paranoid --from-export` | All `13,738` exported declarations (`19` targets) | PASS (`19.0s`; `Lean default kernel accepts the solution`) |
| Rust `nanoda_bin` (independent kernel) | All `13,738` exported declarations (`8,494` theorems) | PASS (`2.19s`; `0` errors; axioms `[Classical.choice, Quot.sound, propext]`) |

The standalone compressed proof export archive `kpw_2003_25pp_export.ndjson.gz` (`11,539,977` bytes; compressed SHA-256 `08142501305c5a109a44b95ebdeebf2e52aadf9554abe5676502b57389850ca7`; uncompressed `kpw_2003_25pp_export.ndjson` SHA-256 `93b5c0bbc4032451c68959c2ceffb03766863ed9e2b94ae69985b29da319fd14`) is attached directly to [Release v1.2.0](https://github.com/zxcipo753/kostochka-pelsmajer-west-equitable-list-coloring/releases/tag/v1.2.0).

To run static source checks, rebuild from source, or replay the published export archive directly:

```sh
python3 lean/check_lean.py --static-only
cd lean && lake --wfail build KPW2003

# Or replay the standalone export from Release v1.2.0:
gzip -dc kpw_2003_25pp_export.ndjson.gz > kpw_2003_25pp_export.ndjson
leanchecker --from-export kpw_2003_25pp_export.ndjson
leanchecker-paranoid --from-export kpw_2003_25pp_export.ndjson
```

## Build the manuscript

With Tectonic or a current TeX Live installation (`latexmk`, pdfLaTeX, and PGF/TikZ), run

```sh
tectonic main.tex
# or: latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

This produces `main.pdf`.

## Supplementary numerical checks

Both scripts use only the Python 3.10+ standard library and supplement the proof (full machine-checked verification is provided by the Lean 4 formalization in [`lean/`](lean/)).

- [`check_counts.py`](check_counts.py) (recorded output in [`counts.json`](counts.json)): exact integer checks of the partial-cover inequality (7), weight conditions on labeled graphs through order 5, Case I and Case II boundary shortfall inequalities in Section 6, and both incidence obstructions in Section 7.
- [`verify_kpw_alldelta.py`](verify_kpw_alldelta.py) (recorded output in [`kpw_alldelta_verification.json`](kpw_alldelta_verification.json)): checks algebraic identities, tests the reverse count in Lemma 4.3, enumerates rooted trees with up to ten full classes for Lemma 5.2, and checks finite families of forests and the three-path calculation.

```sh
python3 check_counts.py
python3 verify_kpw_alldelta.py
```

## Authors and citation

- Qian Peng, corresponding author · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au) · [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)
- Peiwei Wu · [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

See [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json) for citation and deposit metadata.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

Released under the [MIT License](LICENSE).
