import BiologicalProgram.AppendixA

/-!
# Audit: which axioms do the main results depend on?

Open this file in VS Code: each `#print axioms` shows, in the "Lean Infoview" panel,
the axioms used. The expected answer is only `propext`, `Classical.choice` and
`Quot.sound` (the three standard axioms of mathematics in Lean/Mathlib).
If `sorryAx` appeared, there would be an incomplete proof.
-/

#print axioms AppendixA.Φ_eq_sum_of_generations
#print axioms AppendixA.Φ_strictConvexOn
#print axioms AppendixA.deriv2_Φ
#print axioms AppendixA.save_child_iff
#print axioms AppendixA.corruption_never_pays_with_Φ
#print axioms AppendixA.wealth_superlinearity
#print axioms AppendixA.genghis_khan
#print axioms AppendixA.repeated_pd_iff
#print axioms AppendixA.statement_I_pareto
#print axioms AppendixA.statement_II_iff
#print axioms AppendixA.pareto_calibrated
#print axioms AppendixA.altruistic_society_better_for_everyone
#print axioms AppendixA.being_good_is_better
