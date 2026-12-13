# The equitable list coloring conjecture of Kostochka, Pelsmajer and West

**[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)**  
Version 1.1.0 · December 14, 2026 · [Release v1.1.0](https://github.com/zxcipo753/kostochka-pelsmajer-west-equitable-list-coloring/releases/tag/v1.1.0) · [Zenodo concept DOI 10.5281/zenodo.25108240](https://doi.org/10.5281/zenodo.25108240) · [Manuscript](main.pdf) · [LaTeX source](main.tex) · [Lean 4 formalization](lean/) · [Supplementary checks](verify_kpw_alldelta.py)

> **100% End-to-End Lean 4 + Rust `nanoda_bin` Verified (`PASS`):** Complete formalization of the **Kostochka–Pelsmajer–West equitable list coloring conjecture** for all maximum degrees and all orders, together with its supporting theorems, in Lean 4.35.0 + Mathlib under [`lean/`](lean/) (`43` files, `6,564` lines, `0 sorry`, `0 admit`, `0` custom axioms, `0 native_decide`, `0 unsafe`, standard axioms `[propext, Classical.choice, Quot.sound]` only, `13/13` audited targets including `6` native Mathlib `rfl` specification gates and `KPW2003.Audit.verified_bundle`; verified via `lake --wfail build` with `0` errors and `0` warnings, export replay in `leanchecker` and `leanchecker-paranoid`, and independent typechecking of all `13,434` exported declarations (`8,291` theorems) in the Rust kernel `nanoda_bin` with `0` errors).

For every finite simple graph $G$ and every integer $k > \Delta(G)$, any assignment of $k$ colors to each vertex admits a proper coloring from the lists in which each color occurs at most $\lceil |V(G)|/k \rceil$ times.

The [manuscript](main.pdf) contains the proof, three diagrams, and proofs of Hall's and Hajnal–Szemerédi's theorems. The [LaTeX source](main.tex) includes the figures and bibliography.

## Lean 4 formalization and verification

The complete proof of the Main Theorem and its supporting theorems is formalized end to end in **Lean 4 (`leanprover/lean4:v4.35.0`)** with Mathlib (`rev 56a00585`) under [`lean/`](lean/) (`43` `.lean` files: `42` modules in `lean/KPW2003/` plus root `lean/KPW2003.lean`, `6,564` total lines). A static scan via [`lean/check_lean.py`](lean/check_lean.py) finds `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `sorryAx`, `unsafe`, `implemented_by`, or `extern`.

| Declaration | Role | Source | Axioms |
| --- | --- | --- | --- |
| `KPW2003.kpw_equitable_list_coloring` | Main Theorem (KPW conjecture for all $r \ge 0$, $k \ge r+1$, all finite simple graphs) | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.hajnal_szemeredi_theorem` | Hajnal–Szemerédi theorem (Appendix) | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.hall_marriage_theorem` | Hall's marriage theorem (Appendix) | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.small_capacities_theorem` | Small capacities lemma ($n \le 2k$) | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.dominator_forest_theorem` | Unique dominator forest theorem | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.prefix_tail_decomposition_theorem` | Matching deficiency and prefix–tail decomposition | [Main.lean](lean/KPW2003/Main.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.Audit.spec_gate_*` (`6` theorems) | Definitional `rfl` specification gates equating each headline statement directly to expanded Mathlib types | [Audit.lean](lean/KPW2003/Audit.lean) / [SpecGates.lean](lean/KPW2003/SpecGates.lean) | `propext`, `Classical.choice`, `Quot.sound` |
| `KPW2003.Audit.verified_bundle` | Conjunction of all six verified headline specifications | [Audit.lean](lean/KPW2003/Audit.lean) | `propext`, `Classical.choice`, `Quot.sound` |

All `13` exported targets pass build, export replay, and independent Rust kernel checking ([`lean/lean_audit_report.json`](lean/lean_audit_report.json), [`lean/axioms_report.txt`](lean/axioms_report.txt), [`lean/nanoda_report.txt`](lean/nanoda_report.txt), [`lean/leanchecker_report.txt`](lean/leanchecker_report.txt), [`lean/leanchecker_paranoid_report.txt`](lean/leanchecker_paranoid_report.txt)):

| Checker | Scope | Result |
| --- | --- | --- |
| Lean 4.35.0 (`cd lean && lake --wfail build KPW2003`) | All `43` Lean files (`6,564` lines) | PASS (`0` errors, `0` warnings) |
| `leanchecker --from-export` | All `13,434` exported declarations (`13` targets) | PASS (`17.47s`; `Lean default kernel accepts the solution`) |
| `leanchecker-paranoid --from-export` | All `13,434` exported declarations (`13` targets) | PASS (`28.60s`; `Lean default kernel accepts the solution`) |
| Rust `nanoda_bin` (independent kernel) | All `13,434` exported declarations (`8,291` theorems) | PASS (`3.58s`; `0` errors; axioms `[Classical.choice, Quot.sound, propext]`) |

The standalone compressed proof export archive [`lean/kpw_2003_export.ndjson.gz`](lean/kpw_2003_export.ndjson.gz) (`10,795,892` bytes; compressed SHA-256 `0cecac50f06518d6f1eb8e7624dfa6b6220f629c2f6af6ae6b1dd280db6da76f`; uncompressed `kpw_2003_export.ndjson` SHA-256 `a6dd1abc0ede8b05d5ec0e0868f1fe7aeabe4e04d37d1a4ebd2044871fc67dcd`) is included in `lean/` and attached as a release asset on GitHub and Zenodo.

To run static source checks, rebuild from source, or replay the published export archive directly:

```sh
python3 lean/check_lean.py --static-only
cd lean && lake --wfail build KPW2003

# Or replay the standalone export directly:
gunzip -k lean/kpw_2003_export.ndjson.gz
leanchecker --from-export lean/kpw_2003_export.ndjson
leanchecker-paranoid --from-export lean/kpw_2003_export.ndjson
```

## Build the manuscript

With Tectonic or a current TeX Live installation (`latexmk`, pdfLaTeX, and PGF/TikZ), run

```sh
tectonic main.tex
# or: latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

This produces `main.pdf`.

## Supplementary numerical checks

Use Python 3.10 or later. The [verification script](verify_kpw_alldelta.py) uses only the standard library.

```sh
python3 verify_kpw_alldelta.py
```

The script prints a summary and writes `kpw_alldelta_verification.json` beside the script. It checks algebraic identities, tests the reverse count in Lemma 4.3, enumerates rooted trees with up to ten full classes for Lemma 5.2, and checks finite families of forests and the three-path example. These computations supplement the proof; full machine-checked verification is provided by the Lean 4 formalization in [`lean/`](lean/).

## Authors and citation

- Qian Peng, corresponding author · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au) · [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)
- Peiwei Wu · [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)

See [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json) for citation and deposit metadata.

## Author contributions and use of AI

Qian Peng and Peiwei Wu conceived the research program, shaped the mathematical framework and proof strategy, and take responsibility for the content of the paper. An AI assistant (Antigravity) contributed to proof exploration, verification scripting, Lean 4 formalization, and manuscript drafting.

## License

Released under the [MIT License](LICENSE).
