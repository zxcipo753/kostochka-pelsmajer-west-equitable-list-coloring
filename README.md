# The equitable list coloring conjecture of Kostochka, Pelsmajer and West

**Qian Peng and Peiwei Wu** · December 12, 2026

For every finite simple graph $G$ and every integer $k > \Delta(G)$, any assignment of $k$ colors to each vertex admits a proper coloring from the lists in which each color occurs at most $\lceil |V(G)|/k \rceil$ times.

The [manuscript](main.pdf) contains the proof, three diagrams, and proofs of Hall’s and Hajnal–Szemerédi’s theorems. The [LaTeX source](main.tex) includes the figures and bibliography.

## Build

With a current TeX Live installation including `latexmk`, pdfLaTeX, and PGF/TikZ, run

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

This produces `main.pdf`. To remove the auxiliary build files, run `latexmk -c main.tex`.

## Check the calculations

Use Python 3.10 or later. The [verification script](verify_kpw_alldelta.py) uses only the standard library.

```sh
python3 verify_kpw_alldelta.py
```

The script prints a summary and writes `kpw_alldelta_verification.json` beside the script. It checks algebraic identities, tests the reverse count in Lemma 4.3, enumerates rooted trees with up to ten full classes for Lemma 5.2, and checks finite families of forests and the three-path example. These computations supplement the self-contained proof. They do not constitute a formal verification of the theorem.

## Citation

See [CITATION.cff](CITATION.cff) for citation metadata. Direct correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au).
