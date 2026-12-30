# `FractionalCliqueDecomp`: End-to-End Lean 4.37.0 Library

End-to-end Lean 4.37.0 formalization over Mathlib's native `SimpleGraph` for *Minimum Degree Bounds for Fractional Clique Decompositions* by **James Kurz** (`james.kurz@gmail.com`, ORCID `0009-0005-1784-7675`).

## Honest Scope Boundary

- **Proved end-to-end in Lean 4.37.0 (zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):** Every fractional theorem in the manuscript and its appendices (260 audited core theorems/lemmas + 31 verbatim Palomar flagship twins = 291 audited declarations across 19 built files, 30,647 built lines, every file under 4,000 lines):
  - **Conditional upper bounds** (explicit hypothesis `hDP : UnweightedThreshold 3 (1 / 4)` for Delcourt–Postle `arXiv:2606.11178`, never postulated as an axiom): $\delta_{K_4}^* \le 0.863500$, $\delta_{K_5}^* \le 0.901917$, $\delta_{K_r}^* \le 1 - 0.436/r$ ($r \ge 4$), regular and degree-squared $K_4$ bound at $0.8599$, and complete-join constant-negative cut exclusion at $6 - 3\sqrt{3}$.
  - **Self-contained theorems (zero external hypotheses):** 34-leaf Bernstein triangle base $\delta_{K_3}^* \le 0.785$, $\delta_{K_4}^* \le 0.873960$, $\delta_{K_5}^* \le 0.907331$, $\delta_{K_r}^* \le 1 - 0.428/r$ ($r \ge 4$), shifted tail $1 - 0.46/(r + 600)$ ($r \ge 5000$), asymptotic leading constant $c_0 = (\sqrt{352} - 16)/6 \approx 0.460277$, two-class occupancy lower bounds including $\delta_{K_5}^* \ge (14 - 4\sqrt{6})/5 \approx 0.840408$ and its explicit $20{,}000$-vertex witness, sharp $6 - 3\sqrt{3}$ $K_4$ thresholds on arbitrary regular joins (kernel-checked $\mathbb{Q}(\sqrt{3})$ polarization DAG) and irregular 3-part triangle-free joins (degree-4 Bernstein positivity), and 5-vertex integer Flag-SDP bounded-ratio/two-price Farkas obstructions at $\delta \ge 0.8038 n$.
- **Outside Lean:** The transfer from unrestricted fractional thresholds to asymptotic integral $K_r$-decomposition thresholds is cited on paper from Glock–Kühn–Lo–Montgomery–Osthus (`arXiv:1603.04724`, Corollary 1.2).

## 5-Gate Verification

```bash
./verify_all.sh
```

This runs: (1) toolchain and source hygiene (`module` headers, $< 4{,}000$ lines per file, zero `sorry`/`axiom`/`native_decide` in built files), (2) `lake build --wfail` and `lake build PalomarChallenge`, (3) full kernel replay via `lake env leanchecker -v`, (4) 291-declaration `Audit.lean` + full reachable `tools/AxiomSweep.lean`, and (5) `tools/KernelCompare.lean` verifying 0 mismatches across all 31 Palomar theorem statements and definitions.
