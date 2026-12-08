import BiologicalProgram.AppendixA.Games

/-!
# Appendix A — §5: the proof that an altruistic society is better for everyone

**Statement.** (I) For every individual, LDV in an altruistic society is greater than in a
selfish society. (II) In an altruistic society, no one increases their LDV by becoming
selfish.

Structure of the proof (as in the text):
* §5.1 the model (`Society`, `Profile`, `LDVi`);
* §5.2 Step 1 — monotonicity (pure mathematics): `LDVi_monotone`;
* §5.3 Step 2 — cooperation improves the parameters (**empirical premise**, which here
  enters as a *hypothesis* of the theorems and is checked on the calibrated data);
* §5.4 Step 3 — the calculation (calibrated table);
* §5.5 Step 4 — "for everyone" (Pareto): `statement_I_pareto`;
* §5.6 Step 5 — stability: `statement_II_iff`;
* final theorems `altruistic_society_better_for_everyone` and `being_good_is_better`.
-/

namespace AppendixA

/-! ## §5.1 The model -/

/-- Parameters determined by the social environment (which a person does not control alone). -/
structure Society where
  E : ℝ -- life expectancy
  S : ℝ -- offspring survival
  Pr : ℝ -- children's reproductive chance
  ne : ℝ -- average number of children of those who reproduce
  δ : ℝ -- discount per generation
  N : ℝ -- size of the cooperative network
  r : ℝ -- network reciprocity
  R : ℝ -- return per repaid favor
  h : ℝ -- risk of harm
  D : ℝ -- size of the harm

/-- The person's own parameters (held fixed when comparing societies). -/
structure Profile where
  age : ℝ
  Pradd : ℝ -- chance of having additional children
  n : ℝ -- number of existing children
  β : ℝ -- relatedness (0.5)

/-- The society's `q = (Pr × S × nₑ × δ) ÷ 2` (only children who survive can reproduce). -/
noncomputable def Society.q (s : Society) : ℝ := genRatio s.Pr s.S s.ne s.δ

/-- The society's `Φ`. -/
noncomputable def Society.Φ (s : Society) : ℝ := AppendixA.Φ s.q

/-- Individual LDV, with `days` per year and a value `Φv` for Φ:
`LD(E) + Pradd·LDc·β·Φ + n·LDc·S·β·Φ + N·r·R·Φ − N·h·D·Φ`, where `LDc = E × days`.
(The "true" model is `LDV`, below; this form makes it possible to reproduce the table
in the text, which uses 365 days and a rounded Φ.) -/
noncomputable def LDVi (days Φv : ℝ) (p : Profile) (s : Society) : ℝ :=
  (s.E - p.age) * days
    + p.Pradd * (s.E * days) * p.β * Φv
    + p.n * (s.E * days) * s.S * p.β * Φv
    + s.N * s.r * s.R * Φv
    - s.N * s.h * s.D * Φv

/-- The model's LDV (365.25 days per year and the society's exact Φ). -/
noncomputable def LDV (p : Profile) (s : Society) : ℝ := LDVi 365.25 s.Φ p s

/-- The last two terms are the network balance: `N·(r·R − h·D)·Φ`. -/
theorem network_term (days Φv : ℝ) (p : Profile) (s : Society) :
    LDVi days Φv p s = (s.E - p.age) * days + p.Pradd * (s.E * days) * p.β * Φv
      + p.n * (s.E * days) * s.S * p.β * Φv + s.N * (s.r * s.R - s.h * s.D) * Φv := by
  unfold LDVi; ring

/-! ## §5.2 Step 1 — monotonicity (mathematical result) -/

/-- **Step 1, general form.** If society `a` has higher life expectancy and does not worsen
any of the three "social terms" (life × Φ; life × survival × Φ; network balance × Φ),
then **every** person (with `Pradd, n, β ≥ 0`) has a strictly greater LDV in `a`. -/
theorem LDVi_monotone {d Φe Φa : ℝ} {e a : Society} (p : Profile)
    (hd : 0 < d) (hP : 0 ≤ p.Pradd) (hn : 0 ≤ p.n) (hβ : 0 ≤ p.β)
    (hE : e.E < a.E)
    (h2 : e.E * Φe ≤ a.E * Φa)
    (h3 : e.E * e.S * Φe ≤ a.E * a.S * Φa)
    (h4 : e.N * (e.r * e.R - e.h * e.D) * Φe ≤ a.N * (a.r * a.R - a.h * a.D) * Φa) :
    LDVi d Φe p e < LDVi d Φa p a := by
  rw [network_term, network_term]
  have t1 : (e.E - p.age) * d < (a.E - p.age) * d :=
    mul_lt_mul_of_pos_right (by linarith) hd
  have k2 : 0 ≤ p.Pradd * p.β * d := mul_nonneg (mul_nonneg hP hβ) hd.le
  have t2 := mul_le_mul_of_nonneg_left h2 k2
  have k3 : 0 ≤ p.n * p.β * d := mul_nonneg (mul_nonneg hn hβ) hd.le
  have t3 := mul_le_mul_of_nonneg_left h3 k3
  have e2 : ∀ s : Society, ∀ Φv : ℝ,
      p.Pradd * (s.E * d) * p.β * Φv = p.Pradd * p.β * d * (s.E * Φv) := by
    intros; ring
  have e3 : ∀ s : Society, ∀ Φv : ℝ,
      p.n * (s.E * d) * s.S * p.β * Φv = p.n * p.β * d * (s.E * s.S * Φv) := by
    intros; ring
  rw [e2 e, e2 a, e3 e, e3 a]
  linarith

/-- `q` increases with `Pr`, `S`, `nₑ` and `δ` (all non-negative). -/
theorem q_monotone {e a : Society} (hPr : 0 ≤ e.Pr) (hS : 0 ≤ e.S) (hne : 0 ≤ e.ne)
    (hδ : 0 ≤ e.δ) (h1 : e.Pr ≤ a.Pr) (h2 : e.S ≤ a.S) (h3 : e.ne ≤ a.ne) (h4 : e.δ ≤ a.δ) :
    e.q ≤ a.q := by
  unfold Society.q genRatio
  have h12 : e.Pr * e.S ≤ a.Pr * a.S := mul_le_mul h1 h2 hS (le_trans hPr h1)
  have h123 : e.Pr * e.S * e.ne ≤ a.Pr * a.S * a.ne :=
    mul_le_mul h12 h3 hne (mul_nonneg (le_trans hPr h1) (le_trans hS h2))
  have : e.Pr * e.S * e.ne * e.δ ≤ a.Pr * a.S * a.ne * a.δ :=
    mul_le_mul h123 h4 hδ
      (mul_nonneg (mul_nonneg (le_trans hPr h1) (le_trans hS h2)) (le_trans hne h3))
  linarith

/-- **Step 1, the text's form.** Premises on the primitive parameters:
higher `E`; `S` and `q` (hence Φ) no lower; network no smaller; and the per-link
balance `r·R − h·D` no lower and non-negative in the altruistic society (that is, its
network is not an "enemy" in the sense of §3.5). A higher `nₑ` is not required: in §5.3
the altruistic society has *fewer* children per person and still a higher `q`. -/
theorem LDV_monotone_primitive {e a : Society} (p : Profile)
    (hP : 0 ≤ p.Pradd) (hn : 0 ≤ p.n) (hβ : 0 ≤ p.β)
    (hE0 : 0 ≤ e.E) (hS0 : 0 ≤ e.S) (hN0 : 0 ≤ e.N)
    (hqa : a.q < 1)
    (hE : e.E < a.E) (hS : e.S ≤ a.S) (hq : e.q ≤ a.q) (hN : e.N ≤ a.N)
    (hx : e.r * e.R - e.h * e.D ≤ a.r * a.R - a.h * a.D)
    (hxa : 0 ≤ a.r * a.R - a.h * a.D) :
    LDV p e < LDV p a := by
  unfold LDV
  have hΦ : e.Φ ≤ a.Φ := Φ_le_Φ hqa hq
  have hΦe : 0 < e.Φ := Φ_pos (lt_of_le_of_lt hq hqa)
  apply LDVi_monotone p (by norm_num) hP hn hβ hE
  · exact mul_le_mul hE.le hΦ hΦe.le (by linarith)
  · exact mul_le_mul (mul_le_mul hE.le hS hS0 (by linarith)) hΦ hΦe.le
      (mul_nonneg (by linarith) (by linarith))
  · rcases le_or_gt 0 (e.r * e.R - e.h * e.D) with hxe | hxe
    · exact mul_le_mul (mul_le_mul hN hx hxe (by linarith)) hΦ hΦe.le
        (mul_nonneg (by linarith) hxa)
    · have : e.N * (e.r * e.R - e.h * e.D) * e.Φ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hN0 hxe.le) hΦe.le
      have : 0 ≤ a.N * (a.r * a.R - a.h * a.D) * a.Φ :=
        mul_nonneg (mul_nonneg (by linarith) hxa) (by linarith)
      linarith

/-! ## §5.5 Step 4 — Statement (I): Pareto, "for everyone, not just on average" -/

/-- **Statement (I).** Under the empirical premises of Step 2, *every* individual
(of any age, with any number of children, with any additional reproductive chance)
has a strictly greater LDV in the altruistic society: the change is a Pareto improvement. -/
theorem statement_I_pareto {e a : Society}
    (hE0 : 0 ≤ e.E) (hS0 : 0 ≤ e.S) (hN0 : 0 ≤ e.N) (hqa : a.q < 1)
    (hE : e.E < a.E) (hS : e.S ≤ a.S) (hq : e.q ≤ a.q) (hN : e.N ≤ a.N)
    (hx : e.r * e.R - e.h * e.D ≤ a.r * a.R - a.h * a.D)
    (hxa : 0 ≤ a.r * a.R - a.h * a.D) :
    ∀ p : Profile, 0 ≤ p.Pradd → 0 ≤ p.n → 0 ≤ p.β → LDV p e < LDV p a :=
  fun p hP hn hβ =>
    LDV_monotone_primitive p hP hn hβ hE0 hS0 hN0 hqa hE hS hq hN hx hxa

/-! ## §5.6 Step 5 — Statement (II): no one gains by betraying -/

/-- LDV of someone who becomes a free rider in a society `s`: they gain `G` by exploiting
favors, but their reputation drops, the network's reciprocity toward them falls from
`s.r` to `r'`, and their access to mates falls by `ΔRepro`. -/
noncomputable def LDVfreeRider (p : Profile) (s : Society) (r' G ΔRepro : ℝ) : ℝ :=
  LDV p { s with r := r' } + G - ΔRepro

/-- **Statement (II), general form.** Betrayal does not pay exactly when the gain from
exploitation is smaller than the social punishment (network loss + reproductive loss):
`G < N·(r − r')·R·Φ + ΔRepro`. -/
theorem statement_II_iff (p : Profile) (s : Society) (r' G ΔRepro : ℝ) :
    LDVfreeRider p s r' G ΔRepro < LDV p s ↔ G < s.N * (s.r - r') * s.R * s.Φ + ΔRepro := by
  have hΦ : ({ s with r := r' } : Society).Φ = s.Φ := rfl
  have key : LDV p { s with r := r' } = LDV p s - s.N * (s.r - r') * s.R * s.Φ := by
    unfold LDV
    rw [hΦ]
    unfold LDVi
    dsimp only
    ring
  unfold LDVfreeRider
  rw [key]
  constructor <;> intro h <;> linarith

/-- The calibrated societies of §5.3 (Norway/Japan; Brazil; failed state). -/
noncomputable def altruistic : Society :=
  { E := 84, S := 0.995, Pr := 0.92, ne := 1.8, δ := 0.97,
    N := 20, r := 0.65, R := 300, h := 0.01, D := 200 }

noncomputable def mixed : Society :=
  { E := 76, S := 0.95, Pr := 0.80, ne := 2.0, δ := 0.95,
    N := 10, r := 0.40, R := 200, h := 0.10, D := 200 }

noncomputable def selfish : Society :=
  { E := 58, S := 0.85, Pr := 0.55, ne := 3.5, δ := 0.90,
    N := 5, r := 0.15, R := 100, h := 0.30, D := 300 }

/-- The profiles in the table of §5.4 (age 30; children and `Pradd` typical of each society). -/
noncomputable def profileAlt : Profile := { age := 30, Pradd := 0.80, n := 2, β := 0.5 }
noncomputable def profileMix : Profile := { age := 30, Pradd := 0.50, n := 2, β := 0.5 }
noncomputable def profileSelf : Profile := { age := 30, Pradd := 0.15, n := 3, β := 0.5 }

/-! ## §5.3 Step 2 — the calibrated parameters -/

/-- `q → Φ` in the table: 0.799 → 4.98; 0.722 → 3.60; 0.736 → 3.79. -/
theorem q_Φ_table :
    altruistic.q = 0.7991442 ∧ mixed.q = 0.722 ∧ selfish.q = 0.7363125 ∧
    |altruistic.Φ - 4.98| < 0.005 ∧ |mixed.Φ - 3.60| < 0.005 ∧
    |selfish.Φ - 3.79| < 0.005 := by
  simp only [Society.Φ, Society.q, altruistic, mixed, selfish, genRatio, Φ]
  norm_num [abs_lt]

/-! ## §5.4 Step 3 — the calculation -/

/-- **The table in the text, reproduced.** With the text's own conventions
(365 days per year and rounded Φ: 4.98; 3.60; 3.79), the totals are
251,931; 138,787; 117,115 (to within 1 day), and the value of each child is
75,962; 47,435; 34,100. -/
theorem table_5_4_text :
    |LDVi 365 4.98 profileAlt altruistic - 251931| < 1 ∧
    |LDVi 365 3.60 profileMix mixed - 138787| < 1 ∧
    |LDVi 365 3.79 profileSelf selfish - 117115| < 1 ∧
    |84 * 365 * 0.995 * 0.5 * 4.98 - (75962 : ℝ)| < 1 ∧
    |76 * 365 * 0.95 * 0.5 * 3.60 - (47435 : ℝ)| < 1 ∧
    |58 * 365 * 0.85 * 0.5 * 3.79 - (34100 : ℝ)| < 1 := by
  simp only [LDVi, profileAlt, profileMix, profileSelf, altruistic, mixed, selfish]
  norm_num [abs_lt]

/-- **The same calculation with the exact model** (365.25 days and exact Φ): the totals
change by less than 0.2% and the conclusions hold: the altruistic society gives
≈ 2.15 times more LDV (between 2.14 and 2.16). -/
theorem table_5_4_exact :
    252000 < LDV profileAlt altruistic ∧ LDV profileAlt altruistic < 252100 ∧
    138700 < LDV profileMix mixed ∧ LDV profileMix mixed < 138900 ∧
    117200 < LDV profileSelf selfish ∧ LDV profileSelf selfish < 117300 ∧
    2.14 * LDV profileSelf selfish < LDV profileAlt altruistic ∧
    LDV profileAlt altruistic < 2.16 * LDV profileSelf selfish ∧
    LDV profileSelf selfish < LDV profileMix mixed ∧
    LDV profileMix mixed < LDV profileAlt altruistic := by
  simp only [LDV, LDVi, Society.Φ, Society.q, profileAlt, profileMix, profileSelf,
    altruistic, mixed, selfish, genRatio, Φ]
  norm_num

/-- Value of each child, `LDc × S × β × Φ`, in the exact model: a child in the altruistic
society is worth between 2.22 and 2.23 times one in the selfish society
("quality beats quantity"). -/
theorem child_value_exact :
    2.22 * (58 * 365.25 * 0.85 * 0.5 * selfish.Φ) <
      84 * 365.25 * 0.995 * 0.5 * altruistic.Φ ∧
    84 * 365.25 * 0.995 * 0.5 * altruistic.Φ <
      2.23 * (58 * 365.25 * 0.85 * 0.5 * selfish.Φ) := by
  simp only [Society.Φ, Society.q, altruistic, selfish, genRatio, Φ]
  norm_num

/-- The essay's five-generation simulation: 2.66 times more gene-days. -/
theorem five_generations : 2.65 < (536800 : ℝ) / 202100 ∧ (536800 : ℝ) / 202100 < 2.66 := by
  norm_num

/-- **Statement (I) on the calibrated data, for every individual:**
altruistic > mixed > selfish, for any profile with `Pradd, n, β ≥ 0`
(the same person moved from one society to another).

Note: mixed vs. selfish does **not** satisfy the premise "higher q" (0.722 < 0.736: the
failed state's Φ is larger); the comparison holds anyway by the general form of Step 1
(`LDVi_monotone`), because life × Φ, life × S × Φ and the network balance are all larger
in the mixed society. -/
theorem pareto_calibrated (p : Profile) (hP : 0 ≤ p.Pradd) (hn : 0 ≤ p.n) (hβ : 0 ≤ p.β) :
    LDV p selfish < LDV p mixed ∧ LDV p mixed < LDV p altruistic ∧
    LDV p selfish < LDV p altruistic := by
  have hqa : altruistic.q < 1 := by
    simp only [Society.q, altruistic, genRatio]; norm_num
  have AS : LDV p selfish < LDV p altruistic := by
    apply LDV_monotone_primitive p hP hn hβ <;>
      simp only [Society.q, altruistic, selfish, genRatio] <;> norm_num
  have AM : LDV p mixed < LDV p altruistic := by
    apply LDV_monotone_primitive p hP hn hβ <;>
      simp only [Society.q, altruistic, mixed, genRatio] <;> norm_num
  have MS : LDV p selfish < LDV p mixed := by
    unfold LDV
    apply LDVi_monotone p (by norm_num) hP hn hβ <;>
      simp only [Society.Φ, Society.q, mixed, selfish, genRatio, Φ] <;> norm_num
  exact ⟨MS, AM, AS⟩

/-! ### The free-rider case of §5.6 -/

/-- **Statement (II) on the calibrated data.** In the altruistic society, the free rider
gains +5,000, but the reciprocity toward him falls from 0.65 to 0.01 (network loss
≈ 19,123 with Φ = 4.98) and he loses 8,000 in access to mates:
229,808 < 251,931 (text). In the exact model, betrayal does not pay for any profile,
and would pay only with an exploitation gain above ≈ 27,000. -/
theorem free_rider_calibrated :
    -- the numbers in the text
    (20 : ℝ) * (0.65 - 0.01) * 300 * 4.98 = 19123.2 ∧
    (251931 : ℝ) + 5000 - 19123 - 8000 = 229808 ∧
    -- in the exact model, for every profile
    (∀ p : Profile, LDVfreeRider p altruistic 0.01 5000 8000 < LDV p altruistic) ∧
    (∀ p : Profile, ∀ G : ℝ, G ≤ 27000 →
      LDVfreeRider p altruistic 0.01 G 8000 < LDV p altruistic) := by
  have hnet : 19000 < altruistic.N * (altruistic.r - 0.01) * altruistic.R * altruistic.Φ := by
    simp only [Society.Φ, Society.q, altruistic, genRatio, Φ]; norm_num
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro p
    rw [statement_II_iff]; linarith
  · intro p G hG
    rw [statement_II_iff]; linarith

/-! ## Quantitative remarks on §5.4 -/

/-- **Safety × prosperity synergy.** Multiplicative effects `(1+a)(1+b) − 1` exceed the
sum `a + b`. With the isolated values in the text (+22% and +44%), the multiplicative
combination would give +75.7%; the text reports +115% together — more than multiplicative. -/
theorem synergy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a + b < (1 + a) * (1 + b) - 1 := by
  nlinarith

theorem synergy_numbers :
    (1 + 0.22) * (1 + 0.44) - 1 = (0.7568 : ℝ) ∧ (0.22 : ℝ) + 0.44 < 0.7568 ∧
    (0.7568 : ℝ) < 1.15 := by norm_num

/-- **Caveat on convexity in `f`.** The points in the text (+19% at f = 50%,
+55% at 75%, +95% at 90%, +115% at 100%) are **not** convex on the last stretch:
the slope between 90% and 100% (200%/unit) is smaller than between 75% and 90%
(≈ 267%/unit). What the data show is that the biggest jump lies in the transition from
a mixed society to a high-trust one — as the text itself says right after. -/
theorem convexity_in_f_fails_at_end :
    (115 - 95 : ℝ) / (1 - 0.90) < (95 - 55) / (0.90 - 0.75) := by norm_num

/-! ## Conclusion of the proof -/

/-- **Final theorem of Appendix A — "being good is better than being bad".**
Given the empirical premises of Step 2 (cooperation ⇒ longer life, higher offspring
survival, `q` (Φ) no lower, a network no smaller and not an enemy) and the social
punishment of Step 5, the altruistic society:
(I) gives **every** individual a strictly greater LDV (a Pareto improvement); and
(II) is **stable**: no individual increases their LDV by becoming a free rider. -/
theorem altruistic_society_better_for_everyone {e a : Society}
    (hE0 : 0 ≤ e.E) (hS0 : 0 ≤ e.S) (hN0 : 0 ≤ e.N) (hqa : a.q < 1)
    (hE : e.E < a.E) (hS : e.S ≤ a.S) (hq : e.q ≤ a.q) (hN : e.N ≤ a.N)
    (hx : e.r * e.R - e.h * e.D ≤ a.r * a.R - a.h * a.D)
    (hxa : 0 ≤ a.r * a.R - a.h * a.D)
    {r' G ΔRepro : ℝ} (hpun : G < a.N * (a.r - r') * a.R * a.Φ + ΔRepro) :
    (∀ p : Profile, 0 ≤ p.Pradd → 0 ≤ p.n → 0 ≤ p.β → LDV p e < LDV p a) ∧
    (∀ p : Profile, LDVfreeRider p a r' G ΔRepro < LDV p a) :=
  ⟨statement_I_pareto hE0 hS0 hN0 hqa hE hS hq hN hx hxa,
   fun p => (statement_II_iff p a r' G ΔRepro).mpr hpun⟩

/-- **The final theorem applied to the calibrated data** (Norway/Japan vs. failed state),
with no hypothesis left: (I) for every profile and (II) against the free rider of §5.6. -/
theorem being_good_is_better :
    (∀ p : Profile, 0 ≤ p.Pradd → 0 ≤ p.n → 0 ≤ p.β →
      LDV p selfish < LDV p altruistic) ∧
    (∀ p : Profile, LDVfreeRider p altruistic 0.01 5000 8000 < LDV p altruistic) :=
  ⟨fun p hP hn hβ => (pareto_calibrated p hP hn hβ).2.2, free_rider_calibrated.2.2.1⟩

end AppendixA
