# Lean-Verified Bounds on Hegselmann-Krause Freezing Time in Every Dimension

[Read the manuscript](main.pdf) by Ting-Chun Huang. The worst-case time is cubic on the line. In every positive Euclidean dimension the paper gives a cubic lower bound and a uniform upper bound of $116816 n^{7/2}$. A cubic upper bound remains open even in the plane.

* [The proof of Theorem 1.3](highdim.tex) follows the [Euclidean formalization](https://github.com/tch-netizen/hk-freezing-time-exponent/blob/907f59834bd759fb27c7f38565d16424af7512e8/highdim/README.md). The statement appears in [the introduction](opening.tex) and the proof is in Section 11.
* The [proof revision](https://github.com/tch-netizen/hk-freezing-time-exponent/tree/907f59834bd759fb27c7f38565d16424af7512e8) cited in the paper includes the scalar and multidimensional Lean sources. The paper and numerical illustration supply no proof inputs.
* The [bibliography](references.bib) includes links to the original sources. The [chain figure](chain.pdf) was drawn with [TikZ](chain.tex).

## Build the paper

Copy `main.tex`, `main.bbl` and `chain.pdf` into an empty directory. Run the following command twice there with a TeX distribution containing the standard AMS classes, Latin Modern, microtype, geometry, graphics, booktabs and hyperref.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

For editorial changes edit the section files, then run `python3 -B paper/build.py` from the repository root with Python 3.11 or newer, pdfLaTeX and BibTeX. This joins the sections in reading order, regenerates `main.bbl` and checks the final typesetting log. The generated reading copy is `paper/main.pdf`. Adding `--package` creates a three-file source bundle at the repository root and tests it in a fresh directory with two pdfLaTeX passes. This command only writes files locally.
