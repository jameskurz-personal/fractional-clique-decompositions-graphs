# Minimum Degree Bounds for Fractional Clique Decompositions

**James Kurz** · Independent Researcher (`james.kurz@gmail.com` · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675))

![Minimum Degree Bounds for Fractional Clique Decompositions](assets/social-preview.png)

By the iterative absorption theorem of Glock, Kühn, Lo, Montgomery, and Osthus ([`arXiv:1603.04724`](https://arxiv.org/abs/1603.04724)), every unrestricted minimum-degree threshold $\delta_{K_r}^*$ guaranteeing a fractional $K_r$-decomposition of every finite simple graph $G$ with $\delta(G) \ge \delta_{K_r}^* |V(G)|$ transfers directly to the asymptotic threshold $\delta_{K_r}$ for exact integral $K_r$-decompositions. For $r \ge 4$, prior unrestricted bounds stood at Zhang and Ge's $\delta_{K_4}^* \le 31/33 \approx 0.9394$ (permitting a missing-degree fraction of $2/33 \approx 0.0606$) and Montgomery's $\delta_{K_r}^* \le 1 - \frac{1}{100r}$.

Using a coupled vertex-and-edge reweighting method, we raise the permitted missing-degree fraction for $K_4$ from $2/33 \approx 0.0606$ to $0.12604$ unconditionally ($\delta_{K_4}^* \le 0.873960$) and to $0.1365$ assuming Delcourt and Postle's fractional triangle theorem $\delta_{K_3}^* \le 3/4$ ([`arXiv:2606.11178`](https://arxiv.org/abs/2606.11178), giving $\delta_{K_4}^* \le 0.863500$). For general $r \ge 4$, the coefficient of $1/r$ improves over Montgomery's $1/(100r)$ by a factor of $42.8$ unconditionally ($\delta_{K_r}^* \le 1 - 0.428/r$) and $43.6$ assuming $\delta_{K_3}^* \le 3/4$ ($\delta_{K_r}^* \le 1 - 0.436/r$).

**Read the paper:** [`paper/paper.pdf`](paper/paper.pdf) (21 pages, LaTeX source in [`paper/paper.tex`](paper/paper.tex)).

**Companion sequel (Remark 3.5 closed):** The leading-order asymptotic threshold $c_1 = (\sqrt{1 + \mu} - 1)/\mu \approx 0.4657703$ ($\mu = (7\sqrt{7} - 10)/27$) sketched heuristically in Remark 3.5 is proved unconditionally in Lemma 9.1 of [`pair-correlation-realizability-high-dimension`](https://github.com/jameskurz-personal/pair-correlation-realizability-high-dimension) by invoking our Lean-formalized coupled step-transfer theorem (Theorem 3.3) with a $\theta$-matched multiplier, raising $\liminf_{r \to \infty} r(1 - \delta_{K_r}^*)$ from $c_0 \approx 0.460277$ to $c_1 \approx 0.4657703$ and yielding a uniform all-dimension realizability bound for continuum pair correlations.

## Main Results

- **Bounds assuming Delcourt–Postle $\delta_{K_3}^* \le 3/4$ (Theorem A):** Assuming $\delta_{K_3}^* \le 3/4$ ([`arXiv:2606.11178`](https://arxiv.org/abs/2606.11178)), every finite simple graph $G$ on $n$ vertices admits a fractional $K_4$-decomposition when $\delta(G) \ge 0.863500 n$, a fractional $K_5$-decomposition when $\delta(G) \ge 0.901917 n$, and a fractional $K_r$-decomposition when $\delta(G) \ge (1 - 0.436/r)n$ for every $r \ge 4$. Under the same triangle hypothesis, a dedicated linear system shows that $\delta(G)^2 \ge 0.8599 n \overline{\deg}(G)$ (in particular, $k$-regularity with $k \ge 0.8599 n$) suffices for a fractional $K_4$-decomposition.
- **Unconditional bounds (Theorem B):** Without relying on any external preprint (via a self-contained $34$-leaf bivariate Bernstein proof of $\delta_{K_3}^* \le 0.785$), we prove $\delta_{K_4}^* \le 0.873960$, $\delta_{K_5}^* \le 0.907331$, $\delta_{K_r}^* \le 1 - 0.428/r$ for all $r \ge 4$, $\delta_{K_r}^* \le 1 - 0.46/(r + 600)$ for all $r \ge 5000$, and $\liminf_{r \to \infty} r(1 - \delta_{K_r}^*) \ge c_0 = (\sqrt{352} - 16)/6 \approx 0.460277$.
- **Integral transfer (Corollary 1.1):** By Corollary 1.2 of Glock–Kühn–Lo–Montgomery–Osthus ([`arXiv:1603.04724`](https://arxiv.org/abs/1603.04724)), the unrestricted upper bounds in Theorems A and B transfer to the asymptotic integral thresholds $\delta_{K_r}$ for every $r \ge 4$. This transfer does not apply to the regular/degree-squared bound at $0.8599$.
- **Two-class occupancy lower bounds (Theorem C):** For every $r \ge 4$, $\delta_{K_r}^* \ge 1 - d_r$, recovering $6 - 3\sqrt{3} \approx 0.803848$ at $r = 4$ and raising the $K_5$ lower bound from $21/25 = 0.84$ to $(14 - 4\sqrt{6})/5 \approx 0.840408$ via an explicit $20{,}000$-vertex $16{,}808$-regular witness.
- **Appendices A–C:** Appendix A collects the 42-row coupled parameter table; Appendix B proves that $6 - 3\sqrt{3}$ is the exact $K_4$ threshold on arbitrary regular joins (each piece of internal degree at most half its order) and on irregular three-part triangle-free joins; Appendix C proves complete-join constant-negative cut exclusion at $6 - 3\sqrt{3}$ (assuming $\delta_{K_3}^* \le 3/4$) and unconditional $5$-vertex integer Flag-SDP inequalities at $\delta(G) \ge 0.8038 n$ ruling out all two-price and bounded-ratio ($(A/a)(B/b) \le 1.02$) Farkas separators.

## Formalization and Verification

Every fractional theorem in Theorems A–C and Appendices B–C is formalized over Mathlib's `SimpleGraph` in Lean 4.37.0 inside [`lean/`](lean/) (19 built files, 30,647 built lines, 291 checked declarations in `Audit.lean`, 0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`). Every Delcourt–Postle-dependent theorem takes `UnweightedThreshold 3 (1 / 4)` as an explicit hypothesis, not as an axiom. The asymptotic integral transfer (Corollary 1.1) is cited on paper from [`arXiv:1603.04724`](https://arxiv.org/abs/1603.04724).

The pure Python 3 standard-library verifier [`verify/verify_clique_decomp.py`](verify/verify_clique_decomp.py) independently replays all 8 exact rational and integer certificate suites (including [`certs/theorem2_regular_join_cert.json`](certs/theorem2_regular_join_cert.json) and [`certs/theorem4_flag_sdp_certs.json`](certs/theorem4_flag_sdp_certs.json)) with zero third-party packages.

```bash
# Pure-stdlib exact verifier, YAML check, and temp-dir LaTeX build
./verify_all.sh --python-only

# Full suite including Lean 4.37.0 build, kernel replay, and axiom check (requires elan / lake)
./verify_all.sh
```

## Repository Layout

- [`paper/paper.pdf`](paper/paper.pdf) and [`paper/paper.tex`](paper/paper.tex): 21-page manuscript with Appendices A–C.
- [`lean/`](lean/): Lean 4.37.0 library (`FractionalCliqueDecomp/`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `Audit.lean`, `formalization.yaml`, `tools/`, `verify_all.sh`).
- [`verify/verify_clique_decomp.py`](verify/verify_clique_decomp.py) and [`certs/`](certs/): Pure-stdlib 8-suite exact verifier and stored solver-free certificates.
- [`verify_all.sh`](verify_all.sh), [`.github/workflows/verify.yml`](.github/workflows/verify.yml), [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE), and [`paper/LICENSE.md`](paper/LICENSE.md).

## Version History

- **`v1.0.0` (December 30, 2026):** Initial release.

## Program Context

Coupled vertex-and-edge reweighting for graph fractional clique thresholds $\delta_{K_r}^*$ ($r \ge 4$) handles the ordinary-graph regime of **Program IV (Absorbers, Fractional Decompositions & Hypergraph Factors)** ([`program-design-thresholds`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-design-thresholds)).

Its Lean-formalized coupled step-transfer theorem (Theorem 3.3) is invoked directly in Lemma 9.1 of [`pair-correlation-realizability-high-dimension`](https://github.com/jameskurz-personal/pair-correlation-realizability-high-dimension) to close Remark 3.5 unconditionally at $c_1 \approx 0.4657703$ and prove a uniform all-dimension realizability bound for continuum pair correlations. Within Program IV, the hypergraph, partite, and absorber sides are covered in [`hypergraph-fractional-clique-decompositions`](https://github.com/jameskurz-personal/hypergraph-fractional-clique-decompositions), [`fractional-clique-threshold-hypergraphs`](https://github.com/jameskurz-personal/fractional-clique-threshold-hypergraphs), [`hypergraph-hajnal-szemeredi-reductions`](https://github.com/jameskurz-personal/hypergraph-hajnal-szemeredi-reductions), [`pair-marginal-extension-partite-cliques`](https://github.com/jameskurz-personal/pair-marginal-extension-partite-cliques), [`clique-absorber-density`](https://github.com/jameskurz-personal/clique-absorber-density), [`absorber-density-barriers`](https://github.com/jameskurz-personal/absorber-density-barriers), and [`random-hypergraph-decompositions`](https://github.com/jameskurz-personal/random-hypergraph-decompositions). All seven research programs are indexed at [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal).

## About and Disclosure

This manuscript, its Lean 4.37.0 formalization, and its verification suite were developed with extensive AI assistance under the direction of James Kurz. The author has not verified every line of every proof or certificate table by hand, and the manuscript has not yet undergone external peer review. Comments and corrections are welcome at `james.kurz@gmail.com`. Code, Lean files, and certificates are released under the MIT License ([`LICENSE`](LICENSE)); the manuscript, figures, and documentation are released under CC BY 4.0 ([`paper/LICENSE.md`](paper/LICENSE.md)).

- Archival record: [Zenodo Concept DOI 10.5281/zenodo.25776702](https://doi.org/10.5281/zenodo.25776702).
