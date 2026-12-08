import BiologicalProgram.AppendixA.Foundations
import BiologicalProgram.AppendixA.Applications
import BiologicalProgram.AppendixA.Games
import BiologicalProgram.AppendixA.Proof

set_option linter.style.header false

/-!
# Appendix A — The Mathematics of the Biological Program (a Lean 4 formalization)

Formal, machine-checked verification of Appendix A of
*The Rise of Neophilosophy, Book III*, by Leandro Ribeiro Vasconcelos,
which synthesizes the essay
*The Mathematics of Life: The Biological Program and the Calculus of Goods and Bads*
by the same author.

* `Foundations`  — §1–2: units, formulas (1)–(5), derivation of Φ, monotonicity,
  convexity, derivatives, the hierarchy of goods and bads.
* `Applications` — §3: saving one's child, corruption, work, wealth, favors, competition.
* `Games`        — §4: reputation, network altruism, six classic dilemmas.
* `Proof`        — §5: the proof that an altruistic society is better for everyone
  (Statements I and II) and the final theorem `AppendixA.being_good_is_better`.
* `Audit`        — prints the axioms the main results depend on.
-/
