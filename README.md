# The Mathematics of the Biological Program — a Lean 4 formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24984390.svg)](https://doi.org/10.5281/zenodo.24984390)
[![Lean Action CI](https://github.com/Leandro-Ribeiro-Vasconcelos/biological-program-lean4/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Leandro-Ribeiro-Vasconcelos/biological-program-lean4/actions/workflows/lean_action_ci.yml)

Formal, machine-checked verification in **Lean 4** (with **Mathlib**) of Appendix A,
*The Mathematics of the Biological Program*, of **_The Rise of Neophilosophy, Book III_**
by **Leandro Ribeiro Vasconcelos**. Appendix A synthesizes the essay
**_The Mathematics of Life: The Biological Program and the Calculus of Goods and Bads_**
by the same author.

The central result is the Appendix's proof that **an altruistic society is better for
everyone**:

* **(I) Pareto superiority** — every individual has a strictly greater life-day value
  (LDV) in an altruistic society than in a selfish one;
* **(II) Stability** — in an altruistic society, no individual increases their LDV by
  becoming a free rider.

All 106 theorems are proved with **no `sorry`**. Every main result depends only on the
three standard axioms of Lean/Mathlib (`propext`, `Classical.choice`, `Quot.sound`),
as checked by [`Audit.lean`](BiologicalProgram/AppendixA/Audit.lean).

## What is mathematics and what is an empirical premise

The formalization keeps the two apart:

* **Mathematics (proved unconditionally):** the derivation of the Genetic Perpetuation
  Factor `Φ = 1 / (1 − q)` as the sum of all future generations, its monotonicity and
  convexity, its derivatives `Φ' = Φ²` and `Φ'' = 2Φ³`, the monotonicity of individual
  LDV in life expectancy, offspring survival, `Φ` and network reciprocity, the threshold
  theorems (parental sacrifice, trust, enmity, repeated prisoner's dilemma), etc.
* **Empirical premises (stated as hypotheses):** that cooperation raises life
  expectancy, offspring survival and reciprocity (Step 2 of the proof). The general
  theorem `altruistic_society_better_for_everyone` takes these as hypotheses; the theorem
  `being_good_is_better` then checks them on the calibrated data of the Appendix
  (Norway/Japan vs. a failed state), leaving no hypothesis open.
* **The numbers of the Appendix** (tables of `Φ`, the hierarchy of goods and bads,
  corruption, favors, games, the calibrated societies) are recomputed from the formulas
  and checked with `norm_num`.

## Structure

| File | Appendix A | Main results |
| :--- | :--- | :--- |
| [`Foundations.lean`](BiologicalProgram/AppendixA/Foundations.lean) | §1–2 | Formulas (1)–(5); `Φ_eq_sum_of_generations`; `Φ_strictMonoOn`; `Φ_strictConvexOn`; `deriv_Φ`, `deriv2_Φ`; `infinite_half_beats_finite_whole`; the hierarchy of goods and bads |
| [`Applications.lean`](BiologicalProgram/AppendixA/Applications.lean) | §3 | `save_child_iff`, `age_gradient`; `corruption_never_pays_with_Φ`; logistic attractiveness; `wealth_superlinearity`; `genghis_khan` (divergence of the lineage series); favors, `friend_equals_kin`, `enemy_classification`; `differential_amplification` |
| [`Games.lean`](BiologicalProgram/AppendixA/Games.lean) | §4 | `reputation_asymmetry`, `secret_altruism`, `altruism_scales_with_network`; `oneshot_pd_defection_dominates`, `repeated_pd_iff`, `threshold_invariant`, `stag_hunt`, `hawk_dove`, `public_goods_anonymous` |
| [`Proof.lean`](BiologicalProgram/AppendixA/Proof.lean) | §5 | `LDVi_monotone`, `statement_I_pareto`, `statement_II_iff`, the calibrated table, `pareto_calibrated`, `altruistic_society_better_for_everyone`, **`being_good_is_better`** |
| [`Audit.lean`](BiologicalProgram/AppendixA/Audit.lean) | — | `#print axioms` for the main results |

The final theorem, as stated in Lean:

```lean
theorem being_good_is_better :
    (∀ p : Profile, 0 ≤ p.Pradd → 0 ≤ p.n → 0 ≤ p.β →
      LDV p selfish < LDV p altruistic) ∧
    (∀ p : Profile, LDVfreeRider p altruistic 0.01 5000 8000 < LDV p altruistic)
```

## How to verify it yourself

1. Install [Visual Studio Code](https://code.visualstudio.com/) and the
   **Lean 4** extension (`leanprover.lean4`), which installs `elan`, `lean` and `lake`.
2. Clone this repository and, in its folder, run:

   ```bash
   lake exe cache get   # downloads the precompiled Mathlib
   lake build
   ```

   `Build completed successfully` means the Lean kernel has checked every proof.
3. Open `BiologicalProgram/AppendixA/Audit.lean` in VS Code to see the axioms each main
   result depends on.

Every pushed commit is also built automatically by GitHub Actions (see the badge on the
repository page).

## How to cite

Please cite the archived version on Zenodo:

> Vasconcelos, L. R. (2026). *The Mathematics of the Biological Program: a Lean 4
> formalization of Appendix A of The Rise of Neophilosophy, Book III* (software).
> Zenodo. https://doi.org/10.5281/zenodo.24984390

```bibtex
@software{vasconcelos_biological_program_lean4,
  author    = {Vasconcelos, Leandro Ribeiro},
  title     = {The Mathematics of the Biological Program: a Lean 4 formalization
               of Appendix A of The Rise of Neophilosophy, Book III},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24984390},
  url       = {https://doi.org/10.5281/zenodo.24984390}
}
```

The DOI above always resolves to the latest version; each release also has its own DOI
(v1.0.0: [10.5281/zenodo.24984391](https://doi.org/10.5281/zenodo.24984391)).
GitHub's **"Cite this repository"** button (from [`CITATION.cff`](CITATION.cff)) gives
the citation in APA and BibTeX.

## License

The code is released under the [Apache License 2.0](LICENSE).
The book and the essay are © Leandro Ribeiro Vasconcelos and are not covered by this license.
