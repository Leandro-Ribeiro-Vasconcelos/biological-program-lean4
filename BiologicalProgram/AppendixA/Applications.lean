import BiologicalProgram.AppendixA.Foundations
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Appendix A — §3: applications to important questions in life

* §3.1 Saving yourself or saving your child (threshold and age gradient).
* §3.2 Does corruption pay? (even under total impunity).
* §3.3 How much a day of work is worth (logistic attractiveness curve).
* §3.4 Wealth, power and reproductive dominance (superlinearity; Genghis Khan).
* §3.5 Family, friends, strangers and enemies.
* §3.6 Competition and the intensity of emotions.
-/

namespace AppendixA

/-! ## §3.1 Saving yourself or saving your child -/

/-- The father's total value: remaining days + chance of having more children. -/
noncomputable def LDV_father (LDf Pradd LDVchild : ℝ) : ℝ := LDf + Pradd * LDVchild

/-- A1: the father prioritizes himself (father 80%, child 30%). -/
noncomputable def EA1 (LDf Pradd V : ℝ) : ℝ := 0.8 * LDV_father LDf Pradd V + 0.3 * V

/-- A2: the father prioritizes the child (father 40%, child 70%). -/
noncomputable def EA2 (LDf Pradd V : ℝ) : ℝ := 0.4 * LDV_father LDf Pradd V + 0.7 * V

/-- The simplification in the text: `E[A1] − E[A2] = 0.4 × (LDV_father − LDV_child)`. -/
theorem EA1_sub_EA2 (LDf Pradd V : ℝ) :
    EA1 LDf Pradd V - EA2 LDf Pradd V = 0.4 * (LDV_father LDf Pradd V - V) := by
  unfold EA1 EA2; ring

/-- **Parental sacrifice threshold:** saving the child is strictly better
if and only if `Pr_add < 1 − LD_father ÷ LDV_child`. -/
theorem save_child_iff {LDf Pradd V : ℝ} (hV : 0 < V) :
    EA1 LDf Pradd V < EA2 LDf Pradd V ↔ Pradd < 1 - LDf / V := by
  have h := EA1_sub_EA2 LDf Pradd V
  have e : 1 - LDf / V = (V - LDf) / V := by rw [sub_div, div_self hV.ne']
  rw [e, lt_div_iff₀ hV]
  unfold LDV_father at h
  constructor <;> intro h' <;> linarith

/-- **Age gradient (emergent, not imposed):** as the father ages (fewer remaining days
and an additional reproductive chance that does not rise), the advantage of saving
the child strictly increases. -/
theorem age_gradient {LD₁ LD₂ P₁ P₂ V : ℝ} (hV : 0 < V)
    (hLD : LD₂ < LD₁) (hP : P₂ ≤ P₁) :
    EA2 LD₁ P₁ V - EA1 LD₁ P₁ V < EA2 LD₂ P₂ V - EA1 LD₂ P₂ V := by
  unfold EA1 EA2 LDV_father; nlinarith

/-- The table in §3.1 (child's LDV = 53,307): at age 25, A1 beats A2 by only 0.3%
("indifferent"); from age 30 on, saving the child wins, by +5%, +18%, +33% and +72%. -/
theorem father_child_table :
    -- age 25: almost indifferent (A1 wins by less than 0.5%)
    EA2 16436 0.70 53307 < EA1 16436 0.70 53307 ∧
    EA1 16436 0.70 53307 < 1.005 * EA2 16436 0.70 53307 ∧
    -- ages 30, 35, 40 and 50: save the child
    1.05 * EA1 14610 0.60 53307 < EA2 14610 0.60 53307 ∧
    1.17 * EA1 12784 0.40 53307 < EA2 12784 0.40 53307 ∧
    1.32 * EA1 10958 0.25 53307 < EA2 10958 0.25 53307 ∧
    1.72 * EA1 7305 0.05 53307 < EA2 7305 0.05 53307 := by
  unfold EA1 EA2 LDV_father; norm_num

/-- Indifference occurs "just after age 25": interpolating the table's `Pr_add`
linearly between ages 25 and 30, the threshold is crossed before age 26. -/
theorem indifference_just_after_25 :
    -- at 25: Pr_add (0.70) is still above the threshold; at 26 (interpolated): below
    1 - 16436 / 53307 < (0.70 : ℝ) ∧
    (0.70 - 0.02 : ℝ) < 1 - (16436 - (16436 - 14610) / 5) / 53307 := by
  norm_num

/-! ## §3.2 Does corruption pay? -/

/-- Net balance of purely material corruption: gain − prison − career − stress
− (family harm + reputational harm to the children). -/
noncomputable def corruptionBalance
    (G prison career stress pDiv dDiv pRep dRep Vchildren : ℝ) : ℝ :=
  G - prison - career - stress - (pDiv * dDiv + pRep * dRep) * Vchildren

/-- **Children deter corruption:** each additional child strictly lowers the balance,
whenever there is any risk to the family or to reputation. -/
theorem children_deter_corruption {G pr ca st pD dD pR dR v n₁ n₂ : ℝ} (hv : 0 < v)
    (hrisk : 0 < pD * dD + pR * dR) (hn : n₁ < n₂) :
    corruptionBalance G pr ca st pD dD pR dR (n₂ * v) <
      corruptionBalance G pr ca st pD dD pR dR (n₁ * v) := by
  unfold corruptionBalance
  have : 0 < (pD * dD + pR * dR) * ((n₂ - n₁) * v) :=
    mul_pos hrisk (mul_pos (by linarith) hv)
  nlinarith

/-- **Irrational even under total impunity (P(prison) = 0):** it is enough that the
expected harm to the children (plus career and stress) exceeds the material gain. -/
theorem corruption_irrational_under_impunity {G ca st pD dD pR dR V : ℝ}
    (h : G < ca + st + (pD * dD + pR * dR) * V) :
    corruptionBalance G 0 ca st pD dD pR dR V < 0 := by
  unfold corruptionBalance; linarith

/-! The numbers of the case (45-year-old politician, E = 78, two children aged ~10,
R$160/h, R$10 million in illicit money, Φ = 4.17). -/

/-- Value of the existing children: `n × LD(10) × 0.5 × Φ`. -/
noncomputable def Vchildren (n Φv : ℝ) : ℝ := n * LD 78 10 * 0.5 * Φv

/-- `E[A1]` (stay honest): own life + potential for new children + existing children. -/
noncomputable def EA1_honest (n Φv : ℝ) : ℝ :=
  LD 78 45 + 0.10 * LD 78 0 * 0.5 * Φv + Vchildren n Φv

/-- Balance of the case with probability of prison `p` (8 years), career loss
25% × R$8.4M, stress 10 years × 10%, family breakup 20% × 15% and reputation 25% × 10%. -/
noncomputable def caseBalance (p n Φv : ℝ) : ℝ :=
  corruptionBalance (LDV_good 10000000 160) (p * 8 * 365) (0.25 * LDV_good 8400000 160)
    (10 * 365 * 0.10) 0.20 0.15 0.25 0.10 (Vchildren n Φv)

/-- The table in §3.2: `E[A1] ≈ 121,564`, gain `+2,604`, losses `−7,046`,
`E[A2] ≈ 117,122` (−3.7%). -/
theorem corruption_table :
    121563 < EA1_honest 2 4.17 ∧ EA1_honest 2 4.17 < 121564 ∧
    2604 < LDV_good 10000000 160 ∧ LDV_good 10000000 160 < 2605 ∧
    Vchildren 2 4.17 = 103570.29 ∧
    -4443 < caseBalance 0.15 2 4.17 ∧ caseBalance 0.15 2 4.17 < -4442 ∧
    -0.037 < caseBalance 0.15 2 4.17 / EA1_honest 2 4.17 ∧
    caseBalance 0.15 2 4.17 / EA1_honest 2 4.17 < -0.036 := by
  unfold EA1_honest caseBalance corruptionBalance Vchildren LDV_good LD; norm_num

/-- Even under total impunity the balance is ≈ −4,004 days. -/
theorem impunity_numbers :
    -4005 < caseBalance 0 2 4.17 ∧ caseBalance 0 2 4.17 < -4004 := by
  unfold caseBalance corruptionBalance Vchildren LDV_good LD; norm_num

/-- The material gain is ≈ 2% of the genetic estate; the children are ≈ 85% of it. -/
theorem genetic_estate :
    LDV_good 10000000 160 / EA1_honest 2 4.17 < 0.022 ∧
    0.85 < Vchildren 2 4.17 / EA1_honest 2 4.17 := by
  unfold EA1_honest Vchildren LDV_good LD; norm_num

/-- Sensitivity to the number of children: 0 children → +7.0%; 1 → −2.3%; 3 → −4.2%. -/
theorem sensitivity_children :
    0.069 < caseBalance 0.15 0 4.17 / EA1_honest 0 4.17 ∧
    caseBalance 0.15 0 4.17 / EA1_honest 0 4.17 < 0.070 ∧
    -0.023 < caseBalance 0.15 1 4.17 / EA1_honest 1 4.17 ∧
    caseBalance 0.15 1 4.17 / EA1_honest 1 4.17 < -0.022 ∧
    -0.043 < caseBalance 0.15 3 4.17 / EA1_honest 3 4.17 ∧
    caseBalance 0.15 3 4.17 / EA1_honest 3 4.17 < -0.042 := by
  unfold EA1_honest caseBalance corruptionBalance Vchildren LDV_good LD; norm_num

/-- With the Appendix's own formulas, the balance of material corruption with two
children and a 15% chance of prison is a linear function of Φ:
`balance = 30103/24 − 1366.035 × Φ ≈ 1254.3 − 1366.0 × Φ`. -/
theorem balance_linear_in_Φ (Φv : ℝ) :
    caseBalance 0.15 2 Φv = 30103 / 24 - 1366.035 * Φv := by
  unfold caseBalance corruptionBalance Vchildren LDV_good LD; ring

/-- **Sensitivity to Φ (a stronger conclusion than the text's).**
* With the base-case prison risk (15%), the balance is negative for **every** `Φ ≥ 1`
  (the exact threshold is Φ ≈ 0.92, below any admissible Φ).
* With **any** probability of prison `p ≥ 0` (including total impunity),
  the balance is negative for every `Φ ≥ 1.24`.

(The text says corruption "pays again with Φ < 1.5"; the Appendix's own formulas do
not reproduce this — they give a lower threshold.) -/
theorem corruption_never_pays_with_Φ :
    (∀ Φv : ℝ, 1 ≤ Φv → caseBalance 0.15 2 Φv < 0) ∧
    (∀ p Φv : ℝ, 0 ≤ p → 1.24 ≤ Φv → caseBalance p 2 Φv < 0) := by
  refine ⟨?_, ?_⟩
  · intro Φv h
    rw [balance_linear_in_Φ]
    linarith
  · intro p Φv hp h
    have e : caseBalance p 2 Φv = 15625 / 6 - p * 8 * 365 - 546.875 - 365 - 1366.035 * Φv := by
      unfold caseBalance corruptionBalance Vchildren LDV_good LD; ring
    rw [e]
    nlinarith

/-! ## §3.3 How much a day of work is worth -/

/-- Logistic attractiveness as a function of capital `K`. -/
noncomputable def attractiveness (Abase Amax lam Kmid K : ℝ) : ℝ :=
  Abase + (Amax - Abase) / (1 + Real.exp (-lam * (K - Kmid)))

/-- Probability of mating `P_m = P_base × A²`. -/
noncomputable def matingProb (Pbase A : ℝ) : ℝ := Pbase * A ^ 2

/-- Attractiveness always lies between `A_base` and `A_max` (it saturates). -/
theorem attractiveness_bounds {Abase Amax lam Kmid K : ℝ} (hA : Abase < Amax) :
    Abase < attractiveness Abase Amax lam Kmid K ∧
      attractiveness Abase Amax lam Kmid K < Amax := by
  unfold attractiveness
  have he : 0 < Real.exp (-lam * (K - Kmid)) := Real.exp_pos _
  have hd : 0 < Amax - Abase := by linarith
  constructor
  · have : 0 < (Amax - Abase) / (1 + Real.exp (-lam * (K - Kmid))) := div_pos hd (by linarith)
    linarith
  · have : (Amax - Abase) / (1 + Real.exp (-lam * (K - Kmid))) < Amax - Abase := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos hd he]
    linarith

/-- At the inflection point `K = K_mid`, attractiveness is halfway between its bounds. -/
theorem attractiveness_midpoint (Abase Amax lam Kmid : ℝ) :
    attractiveness Abase Amax lam Kmid Kmid = (Abase + Amax) / 2 := by
  unfold attractiveness
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

/-- Attractiveness strictly increases with capital. -/
theorem attractiveness_increasing {Abase Amax lam Kmid K₁ K₂ : ℝ}
    (hA : Abase < Amax) (hlam : 0 < lam) (hK : K₁ < K₂) :
    attractiveness Abase Amax lam Kmid K₁ < attractiveness Abase Amax lam Kmid K₂ := by
  unfold attractiveness
  have he : Real.exp (-lam * (K₂ - Kmid)) < Real.exp (-lam * (K₁ - Kmid)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have he2 : 0 < Real.exp (-lam * (K₂ - Kmid)) := Real.exp_pos _
  have hd : 0 < Amax - Abase := by linarith
  have : (Amax - Abase) / (1 + Real.exp (-lam * (K₁ - Kmid))) <
      (Amax - Abase) / (1 + Real.exp (-lam * (K₂ - Kmid))) :=
    div_lt_div_of_pos_left hd (by positivity) (by linarith)
  linarith

/-- And so the probability of mating also increases with capital. -/
theorem matingProb_increasing {Pbase Abase Amax lam Kmid K₁ K₂ : ℝ}
    (hP : 0 < Pbase) (hA0 : 0 ≤ Abase) (hA : Abase < Amax) (hlam : 0 < lam) (hK : K₁ < K₂) :
    matingProb Pbase (attractiveness Abase Amax lam Kmid K₁) <
      matingProb Pbase (attractiveness Abase Amax lam Kmid K₂) := by
  unfold matingProb
  have h1 := (attractiveness_bounds (lam := lam) (Kmid := Kmid) (K := K₁) hA).1
  have h2 := attractiveness_increasing (Kmid := Kmid) hA hlam hK
  have : 0 < attractiveness Abase Amax lam Kmid K₁ := by linarith
  have hsq : attractiveness Abase Amax lam Kmid K₁ ^ 2 <
      attractiveness Abase Amax lam Kmid K₂ ^ 2 := by
    nlinarith
  exact mul_lt_mul_of_pos_left hsq hP

/-- The numbers of §3.3 (age 30, R$100,000, R$50/h, A = 0.333):
`P_m ≈ 1.66%`, `E[LDV_offspring] ≈ 1,197`/year; one day of work yields ≈ +1.68
against a cost of 1/3 of a day: net ≈ +1.34 life-days per day worked. -/
theorem workday_value :
    matingProb 0.15 0.333 = 0.01663335 ∧
    1196 < 0.01663335 * 1.5 * 0.90 * LDV_offspring (LD 70 0) 0.5 4.17 ∧
    0.01663335 * 1.5 * 0.90 * LDV_offspring (LD 70 0) 0.5 4.17 < 1198 ∧
    1.34 < 0.004 * 0.35 * (0.01663335 * 1.5 * 0.90 * LDV_offspring (LD 70 0) 0.5 4.17)
      - 8 / 24 ∧
    0.004 * 0.35 * (0.01663335 * 1.5 * 0.90 * LDV_offspring (LD 70 0) 0.5 4.17)
      - 8 / 24 < 1.35 := by
  unfold matingProb LDV_offspring LD; norm_num

/-- **Investing directly in one's children:** raising their reproductive chance
(Pr₁ < Pr₂) raises Φ and yields a positive gain across all `n` children. -/
theorem parental_investment_pos {n LDc β S ne δ Pr₁ Pr₂ : ℝ}
    (hn : 0 < n) (hLD : 0 < LDc) (hβ : 0 < β) (hS : 0 < S) (hne : 0 < ne) (hδ : 0 < δ)
    (hPr : Pr₁ < Pr₂) (hq : genRatio Pr₂ S ne δ < 1) :
    0 < n * LDc * β * (Φ (genRatio Pr₂ S ne δ) - Φ (genRatio Pr₁ S ne δ)) := by
  have := Φ_lt_Φ hq (genRatio_lt_genRatio_Pr hS hne hδ hPr)
  have : 0 < Φ (genRatio Pr₂ S ne δ) - Φ (genRatio Pr₁ S ne δ) := by linarith
  exact mul_pos (mul_pos (mul_pos hn hLD) hβ) this

/-- Raising Pr from 0.80 to 0.82 increases Φ by ≈ 0.36. -/
theorem Φ_increase_082 :
    0.35 < Φ (genRatio 0.82 1 2 0.95) - Φ (genRatio 0.80 1 2 0.95) ∧
    Φ (genRatio 0.82 1 2 0.95) - Φ (genRatio 0.80 1 2 0.95) < 0.36 := by
  unfold Φ genRatio; norm_num

/-! ## §3.4 Wealth, power and reproductive dominance -/

/-- Reproductive value `LDV_repro = n × LD_child × β × Φ`. -/
noncomputable def LDV_repro (n LDc β Φv : ℝ) : ℝ := n * LDc * β * Φv

/-- The decomposition in the text: the ratio of reproductive values is the product
of three ratios (number of children × children's life-days × Φ). -/
theorem wealth_ratio_decomposition {n₁ n₂ L₁ L₂ β Φ₁ Φ₂ : ℝ}
    (hn : n₁ ≠ 0) (hL : L₁ ≠ 0) (hβ : β ≠ 0) (hΦ : Φ₁ ≠ 0) :
    LDV_repro n₂ L₂ β Φ₂ / LDV_repro n₁ L₁ β Φ₁ = (n₂ / n₁) * (L₂ / L₁) * (Φ₂ / Φ₁) := by
  unfold LDV_repro; field_simp

/-- **Theorem of reproductive dominance by wealth (correct form).**
If `k` times more wealth supports at least `k` times as many children, without shortening
the children's lives, and raises Φ, then reproductive value grows *more* than `k` times. -/
theorem wealth_superlinearity {k n₁ n₂ L₁ L₂ β Φ₁ Φ₂ : ℝ}
    (hk : 0 < k) (hn₁ : 0 < n₁) (hL₁ : 0 < L₁) (hβ : 0 < β) (hΦ₁ : 0 < Φ₁)
    (hn : k * n₁ ≤ n₂) (hL : L₁ ≤ L₂) (hΦ : Φ₁ < Φ₂) :
    k * LDV_repro n₁ L₁ β Φ₁ < LDV_repro n₂ L₂ β Φ₂ := by
  unfold LDV_repro
  have a : (k * n₁) * L₁ ≤ n₂ * L₂ := mul_le_mul hn hL hL₁.le (by nlinarith [mul_pos hk hn₁])
  have b : (k * n₁) * L₁ * β ≤ n₂ * L₂ * β := mul_le_mul_of_nonneg_right a hβ.le
  have c : 0 < (k * n₁) * L₁ * β := mul_pos (mul_pos (mul_pos hk hn₁) hL₁) hβ
  calc k * (n₁ * L₁ * β * Φ₁) = (k * n₁) * L₁ * β * Φ₁ := by ring
    _ < (k * n₁) * L₁ * β * Φ₂ := mul_lt_mul_of_pos_left hΦ c
    _ ≤ n₂ * L₂ * β * Φ₂ := mul_le_mul_of_nonneg_right b (by linarith)

/-- **Caveat (counterexample):** "supporting more children with no lower Pr" is *not
enough* for superlinearity. With `k = 10`, 3 children instead of 2, the same life-days
and the same Φ, reproductive value grows only 1.5 times. What is needed is that the
product of the three ratios exceed `k` (for instance, `n` growing at least `k` times,
as above). -/
theorem superlinearity_needs_hypothesis :
    LDV_repro 3 25567.5 0.5 (25 / 6) < 10 * LDV_repro 2 25567.5 0.5 (25 / 6) := by
  unfold LDV_repro; norm_num

/-- The numbers of §3.4: worker 106,614; rich (10 children, E = 76, Φ = 10.26)
1,423,062; ratio ≈ 13.3 > 10. -/
theorem wealth_numbers :
    LDV_repro 2 (LD 70 0) 0.5 4.17 = 106616.475 ∧
    LDV_repro 10 (76 * 365) 0.5 10.26 = 1423062 ∧
    13.3 < LDV_repro 10 (76 * 365) 0.5 10.26 / LDV_repro 2 (LD 70 0) 0.5 4.17 := by
  unfold LDV_repro LD; norm_num

/-- If `q ≥ 1`, every term `qⁿ ≥ 1`. -/
theorem one_le_pow_of_one_le' {q : ℝ} (hq : 1 ≤ q) (n : ℕ) : 1 ≤ q ^ n :=
  one_le_pow₀ hq

/-- **Unbounded lineage:** if `q ≥ 1`, the sum of the first `N` generations is ≥ `N`. -/
theorem partial_sum_unbounded {q : ℝ} (hq : 1 ≤ q) (N : ℕ) :
    (N : ℝ) ≤ ∑ k ∈ Finset.range N, q ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [one_le_pow_of_one_le' hq N]

/-- **Divergence of Φ:** if `q ≥ 1`, the series over generations does not converge. -/
theorem lineage_diverges {q : ℝ} (hq : 1 ≤ q) : ¬ Summable (fun n : ℕ => q ^ n) := by
  rw [summable_geometric_iff_norm_lt_one, Real.norm_eq_abs,
    abs_of_pos (show (0 : ℝ) < q by linarith)]
  exact not_lt.mpr hq

/-- **Genghis Khan (the asymptotic case):** Pr ≈ 0.99, nₑ ≈ 3, δ = 0.95 give
`q = 1.41075 > 1`: the series diverges (exponential growth of the lineage). -/
theorem genghis_khan :
    genRatio 0.99 1 3 0.95 = 1.41075 ∧
      ¬ Summable (fun n : ℕ => (genRatio 0.99 1 3 0.95) ^ n) := by
  have h : genRatio 0.99 1 3 0.95 = 1.41075 := by unfold genRatio; norm_num
  exact ⟨h, lineage_diverges (by rw [h]; norm_num)⟩

/-! ## §3.5 Family, friends, strangers and enemies -/

/-- Expected value of a favor of cost `C`: genetic, reciprocal and risk channels. -/
noncomputable def favor (C β B r R h D Φv : ℝ) : ℝ :=
  -C + β * B * Φv + r * R * Φv - h * D * Φv

/-- The table in §3.5 (C = 100, B = R = 500, D = 300, Φ = 4.17). -/
theorem favor_table :
    favor 100 0.5 500 0.90 500 0.02 300 4.17 = 2793.98 ∧    -- sibling
    favor 100 0 500 0.85 500 0.03 300 4.17 = 1634.72 ∧      -- close friend
    favor 100 0.125 500 0.60 500 0.05 300 4.17 = 1349.075 ∧ -- cousin
    favor 100 0 500 0.15 500 0.10 300 4.17 = 87.65 ∧        -- stranger
    favor 100 0 500 0.05 500 0.40 500 4.17 = -829.75 := by  -- enemy (D = 500)
  unfold favor; norm_num

/-- The hierarchy Family > Friends > Strangers > Enemies "falls out of the equation". -/
theorem social_hierarchy :
    favor 100 0 500 0.05 500 0.40 500 4.17 < 0 ∧
    0 < favor 100 0 500 0.15 500 0.10 300 4.17 ∧
    favor 100 0 500 0.15 500 0.10 300 4.17 < favor 100 0.125 500 0.60 500 0.05 300 4.17 ∧
    favor 100 0.125 500 0.60 500 0.05 300 4.17 < favor 100 0 500 0.85 500 0.03 300 4.17 ∧
    favor 100 0 500 0.85 500 0.03 300 4.17 < favor 100 0.5 500 0.90 500 0.02 300 4.17 := by
  unfold favor; norm_num

/-- **A loyal friend ≡ a relative:** a friend (β = 0) with reciprocity `r` is worth the
same as a relative (r = 0) with `β = r × R ÷ B`; if `R = B`, with `β = r`. -/
theorem friend_equals_kin (C B r R h D Φv : ℝ) (hB : B ≠ 0) :
    favor C 0 B r R h D Φv = favor C (r * R / B) B 0 R h D Φv := by
  unfold favor; field_simp; ring

/-- **Trust threshold:** a favor to a non-relative pays off if and only if
`r > (C + h·D·Φ) ÷ (R·Φ)`. -/
theorem reciprocity_threshold {C B r R h D Φv : ℝ} (hR : 0 < R) (hΦ : 0 < Φv) :
    0 < favor C 0 B r R h D Φv ↔ (C + h * D * Φv) / (R * Φv) < r := by
  unfold favor
  rw [div_lt_iff₀ (mul_pos hR hΦ)]
  constructor <;> intro h' <;> linarith

/-- With the numbers of the text (h = 0.03) the threshold is ≈ 6.6%. -/
theorem threshold_66 :
    0.065 < (100 + 0.03 * 300 * 4.17) / (500 * 4.17 : ℝ) ∧
    (100 + 0.03 * 300 * 4.17) / (500 * 4.17 : ℝ) < 0.067 := by norm_num

/-- Φ lowers the trust threshold needed to cooperate with non-relatives. -/
theorem Φ_lowers_threshold {C h D R Φ₁ Φ₂ : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hΦ₁ : 0 < Φ₁) (hΦ : Φ₁ < Φ₂) :
    (C + h * D * Φ₂) / (R * Φ₂) < (C + h * D * Φ₁) / (R * Φ₁) := by
  have hΦ₂ : 0 < Φ₂ := by linarith
  rw [div_lt_div_iff₀ (mul_pos hR hΦ₂) (mul_pos hR hΦ₁)]
  nlinarith [mul_pos (mul_pos hC hR) (sub_pos.mpr hΦ)]

/-- **Enemy classification:** if `h × D > r × R + β × B`, every favor has negative
expected value. -/
theorem enemy_classification {C β B r R h D Φv : ℝ} (hC : 0 < C) (hΦ : 0 < Φv)
    (h' : r * R + β * B < h * D) : favor C β B r R h D Φv < 0 := by
  unfold favor
  have := mul_lt_mul_of_pos_right h' hΦ
  nlinarith

/-- Φ amplifies symmetrically: for an enemy, a larger Φ makes each favor worse. -/
theorem Φ_amplifies_enemy_loss {C β B r R h D Φ₁ Φ₂ : ℝ}
    (h' : r * R + β * B < h * D) (hΦ : Φ₁ < Φ₂) :
    favor C β B r R h D Φ₂ < favor C β B r R h D Φ₁ := by
  unfold favor; nlinarith

/-- Twenty favors to an enemy destroy ≈ 16,600 days; each one ≈ 2.3 years. -/
theorem twenty_favors_to_enemy :
    20 * favor 100 0 500 0.05 500 0.40 500 4.17 = -16595 ∧
    2.2 < -favor 100 0 500 0.05 500 0.40 500 4.17 / 365 ∧
    -favor 100 0 500 0.05 500 0.40 500 4.17 / 365 < 2.3 := by
  unfold favor; norm_num

/-! ## §3.6 Competition and the intensity of emotions -/

/-- Multiplier of a stake whose reproductive share is `f`. -/
noncomputable def stakeMultiplier (f Φv : ℝ) : ℝ := (1 - f) + f * Φv

/-- **Differential amplification:** if the sexual contest has a larger reproductive
share than the material one and Φ > 1, Φ widens the ratio between what is at stake
in each (which is why jealousy is more intense than envy). -/
theorem differential_amplification {Ss Sm fs fm Φv : ℝ} (hSs : 0 < Ss) (hSm : 0 < Sm)
    (hfm : 0 ≤ fm) (hf : fm < fs) (hΦ : 1 < Φv) :
    Ss / Sm < (Ss * stakeMultiplier fs Φv) / (Sm * stakeMultiplier fm Φv) := by
  unfold stakeMultiplier
  have hMm : 0 < (1 - fm) + fm * Φv := by nlinarith
  have hlt : (1 - fm) + fm * Φv < (1 - fs) + fs * Φv := by nlinarith
  rw [div_lt_div_iff₀ hSm (mul_pos hSm hMm)]
  have := mul_lt_mul_of_pos_left hlt (mul_pos hSs hSm)
  nlinarith

/-- The numbers of §3.6: the promotion is 94% reproductive; the contest for a fertile
partner involves ≈ 9.7 times more than the promotion. -/
theorem competition_numbers :
    0.94 < (5267 : ℝ) / (5267 + 333) ∧
    LDV_offspring (2 * LD 70 0) 0.5 4.17 = 106616.475 ∧
    9.6 < (108500 : ℝ) / 11200 ∧ (108500 : ℝ) / 11200 < 9.7 := by
  unfold LDV_offspring LD; norm_num

end AppendixA
