# Flood polynomial: path factors and three-vertex counts

The flood polynomial of a graph counts, by size, the starting sets of vertices that eventually make every vertex wet when a vertex becomes wet once two of its neighbors are. This project answers two questions from Saoub, Weselcouch, Wilhoit, and Wills, [*The flood polynomial of a graph*](https://arxiv.org/abs/2504.04233v1) (arXiv:2504.04233v1; question numbers refer to this version), and checks the answers in Lean 4 with Mathlib.

The paper and release v1.0.0 are archived on Zenodo: [doi:10.5281/zenodo.24873142](https://doi.org/10.5281/zenodo.24873142).

**Question 6.2.** The flood polynomial of the path $P_n$ is the flood polynomial of $P_m$ times that of a graph $H$ exactly when $n=m$, or $(m,n)=(1,2)$, or $m\geq 3$ and $n=2^r m$ with $r\geq 1$. In the last case $H$ is the disjoint union of the cycles of lengths $m,2m,\dots,2^{r-1}m$. For example, $P_{12}$ factors as $P_3$ times $C_3\sqcup C_6$.

**Cycles.** For $m,n\geq 3$, the flood polynomial of $C_n$ is that of $C_m$ times that of a graph $H$ only when $n=m$ and $H$ is empty.

**Question 6.1.** For a graph on $N\geq 3$ vertices, the coefficient of $x^{N-3}$ is $\binom{\mathrm{el}}{3}-\mathrm{tr}\,(\mathrm{el}-2)+p+2\kappa-\tau-\pi$. Here $\mathrm{el}$ counts vertices of degree at least two and $\mathrm{tr}$ counts triggers (edges between two vertices of degree two). The other four terms count three-vertex configurations defined by degrees: induced paths of degree-two vertices ($p$), triangle components ($\kappa$), triangles with all degrees at most three and at most one of degree two ($\tau$), and induced paths whose ends have degree two and whose middle has degree three ($\pi$). So the flood polynomial determines $p+2\kappa-\tau-\pi$, and no other combination of these four counts. For the plain induced triple counts, only multiples of the total number of triples are determined. Four connected graphs on twelve vertices show this.

**Other results.** Each coefficient of a flood polynomial counts dry sets of a fixed size, and whether a set counts depends only on the edges inside it and on degrees capped at one more than its size. For graphs of maximum degree two, the reversed flood polynomial is an independence polynomial; for a cycle it is the cycle's own independence polynomial.

## Where to look

- [paper/main.tex](paper/main.tex) is the manuscript, with all proofs and the map from each step to its Lean declaration.
- [proof.md](proof.md) outlines the path-factor argument and maps each step to its Lean declaration and file.

## Reproducing the checks

With the pinned Lean toolchain and a compiled Mathlib available, run `lean/check.sh`. It builds the Lean library and audits the axioms of the declarations listed in `lean/AxiomAudit.lean`.

To build the manuscript, run `pdflatex` twice from `paper/`:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -jobname=flood-polynomial -output-directory=build main.tex
```

This writes `paper/build/flood-polynomial.pdf`. `python3 verify_small.py` is an independent brute-force check on small cases. It agrees with the classification for paths on at most 18 vertices whose cofactor would have at most six vertices.

## Use of AI tools

GPT-6.2 Sol (OpenAI), run in Codex, was used for proof development, Lean formalization, a first draft of the paper, and a readability review. Claude Sonnet 5.5 (Anthropic), run in Claude Code, was used for parts of the path-factor proof and its formalization. Claude Opus 5.5 (Anthropic), run in Claude Code, was used for the third-coefficient and cycle results and their formalization. Both Claude models were also used for writing and editing.

## License and citation

The Lean code and scripts are under the Apache License 2.0 ([LICENSE](LICENSE)). The files in `lean/FloodPolynomial/Source/` are adapted from Google DeepMind's [formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2504.04233), also Apache-2.0. The manuscript is under CC BY 4.0 ([paper/LICENSE](paper/LICENSE)). Citation data is in [CITATION.cff](CITATION.cff).
