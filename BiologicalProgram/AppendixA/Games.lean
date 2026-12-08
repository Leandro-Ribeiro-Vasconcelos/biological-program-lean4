import BiologicalProgram.AppendixA.Applications

/-!
# Appendix A — §4: from the individual to the group (altruism and game theory)

* §4.1 Altruism as an investment: asymmetric reputation, network reciprocity,
  secret altruism, network scaling.
* §4.2 Six classic dilemmas: multiplier `0.4 + 0.6·Φ`, prisoner's dilemma
  (one-shot and repeated, threshold `w ≥ (T − R) ÷ (T − P)`), stag hunt, hawk–dove,
  anonymous public goods.
-/

namespace AppendixA

/-! ## §4.1 Altruism as an investment -/

/-- Reputation after `a` observed altruistic acts and `e` selfish acts, with gain `α`
per altruistic act and loss `γ` per selfish act (in the text, α = 0.05 and γ = 0.08). -/
noncomputable def reputation (ρ₀ α γ a e : ℝ) : ℝ := ρ₀ + α * a - γ * e

/-- Reciprocity of the whole network as a function of reputation: `r(ρ) = 0.20 + 0.50·ρ`. -/
noncomputable def reciprocity (ρ : ℝ) : ℝ := 0.20 + 0.50 * ρ

/-- **Reputation is easier to lose than to gain:** if `α < γ`, one altruistic act
followed by one selfish act leaves reputation below its starting point. -/
theorem reputation_asymmetry {ρ₀ α γ : ℝ} (h : α < γ) :
    reputation ρ₀ α γ 1 1 < reputation ρ₀ α γ 0 0 := by
  unfold reputation; linarith

/-- Each observed altruistic act (+0.05 reputation) raises the reciprocity of **each**
network member by 0.025; in a network of 10 people, +0.25 in total. -/
theorem network_return (ρ : ℝ) :
    reciprocity (ρ + 0.05) - reciprocity ρ = 0.025 ∧ 10 * (0.025 : ℝ) = 0.25 := by
  unfold reciprocity; constructor <;> ring

/-- The values of `r` in the table of §4.1: 0.325; 0.425; 0.60. -/
theorem reciprocity_table :
    reciprocity 0.25 = 0.325 ∧ reciprocity 0.45 = 0.425 ∧ reciprocity 0.80 = 0.60 := by
  unfold reciprocity; norm_num

/-- The rows of the table in §4.1 (Φ = 4.17): selfish +235; selective +2,150;
generous +6,831; the generous person gets ≈ 29 times more; without Φ, ≈ +1,638. -/
theorem altruism_table :
    100 + 10 * 0.325 * 200 * 4.17 * (0.05 : ℝ) = 235.525 ∧
    -100 + 2127 + 373 - (250 : ℝ) = 2150 ∧
    -100 + 6255 + 1001 - (325 : ℝ) = 6831 ∧
    29 < (6831 : ℝ) / 235.525 ∧
    1638 < (6831 : ℝ) / 4.17 ∧ (6831 : ℝ) / 4.17 < 1639 := by
  norm_num

/-- Value of an altruistic act of cost `C` with direct return `Rd` in a network of `N`
people; the act raises reputation by `Δρ` if it is observed, and each point of
reputation raises each member's reciprocity by `ε`. -/
noncomputable def actValue (C Rd N ε Δρ R Φv : ℝ) (observed : Bool) : ℝ :=
  -C + Rd + (bif observed then N * (ε * Δρ) * R * Φv else 0)

/-- **Secret altruism:** with no observers, the network gain is zero; the act pays off
only if the direct return exceeds the cost. -/
theorem secret_altruism (C Rd N ε Δρ R Φv : ℝ) :
    actValue C Rd N ε Δρ R Φv false = Rd - C := by
  unfold actValue; rw [Bool.cond_false]; ring

/-- **Being seen is worth something:** the same act, when observed, is worth strictly
more than in secret, and the premium is `N·ε·Δρ·R·Φ` — proportional to the size of the
network and to Φ. -/
theorem observed_worth_more {C Rd N ε Δρ R Φv : ℝ} (hN : 0 < N) (hε : 0 < ε) (hΔ : 0 < Δρ)
    (hR : 0 < R) (hΦ : 0 < Φv) :
    actValue C Rd N ε Δρ R Φv false < actValue C Rd N ε Δρ R Φv true := by
  unfold actValue; rw [Bool.cond_false, Bool.cond_true]
  have : 0 < N * (ε * Δρ) * R * Φv := mul_pos (mul_pos (mul_pos hN (mul_pos hε hΔ)) hR) hΦ
  linarith

/-- **Network scaling:** if the expected return per member exceeds the risk
(`h·D < r·R`), larger networks make altruism strictly more profitable. -/
theorem altruism_scales_with_network {C r R h D Φv N₁ N₂ : ℝ} (hΦ : 0 < Φv)
    (hnet : h * D < r * R) (hN : N₁ < N₂) :
    -C + N₁ * (r * R - h * D) * Φv < -C + N₂ * (r * R - h * D) * Φv := by
  have : 0 < (r * R - h * D) * Φv := mul_pos (by linarith) hΦ
  nlinarith

/-! ## §4.2 Six classic dilemmas -/

/-- The multiplier of §4.2: 60% of the gain is reproductive, `0.4 + 0.6 × 4.17 = 2.902`. -/
theorem games_multiplier : stakeMultiplier 0.6 4.17 = 2.902 := by
  unfold stakeMultiplier; norm_num

theorem stakeMultiplier_pos {f Φv : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hΦ : 0 < Φv) :
    0 < stakeMultiplier f Φv := by
  unfold stakeMultiplier
  rcases hf0.lt_or_eq with h | h
  · have : 0 < f * Φv := mul_pos h hΦ
    linarith
  · subst h; norm_num

theorem stakeMultiplier_gt_one {f Φv : ℝ} (hf : 0 < f) (hΦ : 1 < Φv) :
    1 < stakeMultiplier f Φv := by
  unfold stakeMultiplier; nlinarith

/-- The converted values in the table of §4.2 (base × 2.902). -/
theorem games_table_values :
    500 * (2.902 : ℝ) = 1451 ∧ 300 * (2.902 : ℝ) = 870.6 ∧
    200 * (2.902 : ℝ) = 580.4 ∧ 800 * (2.902 : ℝ) = 2321.6 ∧
    -50 * (2.902 : ℝ) = -145.1 ∧ 75 * (2.902 : ℝ) = 217.65 ∧
    120 * (2.902 : ℝ) = 348.24 ∧ 70 * (2.902 : ℝ) = 203.14 := by
  norm_num

/-- The winners in the table of §4.2: selfishness wins only in the two scenarios with no
future and no observers (2 of 7 ≈ 29%); in the repeated dilemma, tit-for-tat yields
≈ 12.4 times more. -/
theorem games_table_winners :
    (870 : ℝ) < 1451 ∧ (203 : ℝ) < 348 ∧                          -- selfishness wins
    (726 : ℝ) < 8990 ∧ (580 : ℝ) < 2322 ∧ (-145 : ℝ) < 218 ∧
    (-652 : ℝ) < 4792 ∧ (-365 : ℝ) < 1588 ∧                        -- altruism wins
    (2 : ℝ) / 7 < 0.29 ∧ 12.3 < (8990 : ℝ) / 726 := by
  norm_num

/-- **One-shot prisoner's dilemma (no future, no observers):** with `T > R` and `P > S`,
defection dominates cooperation — and multiplying payoffs by Φ does not change this. -/
theorem oneshot_pd_defection_dominates {T R P S m : ℝ} (hm : 0 < m) (hTR : R < T)
    (hPS : S < P) : R * m < T * m ∧ S * m < P * m :=
  ⟨mul_lt_mul_of_pos_right hTR hm, mul_lt_mul_of_pos_right hPS hm⟩

/-- Value of cooperating forever in a game that continues with probability `w`:
`R + wR + w²R + … = R ÷ (1 − w)`. -/
theorem value_cooperate_forever {w R : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    ∑' n : ℕ, w ^ n * R = R / (1 - w) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
  ring

/-- **Repeated prisoner's dilemma:** cooperating forever (`R ÷ (1 − w)`) is at least as
good as defecting once and being punished forever (`T + w·P ÷ (1 − w)`)
if and only if `w ≥ (T − R) ÷ (T − P)`. -/
theorem repeated_pd_iff {T R P w : ℝ} (hTP : P < T) (hw : w < 1) :
    T + w * P / (1 - w) ≤ R / (1 - w) ↔ (T - R) / (T - P) ≤ w := by
  have h1 : 0 < 1 - w := by linarith
  have h2 : 0 < T - P := by linarith
  rw [div_le_iff₀ h2, ← sub_nonneg]
  have e : R / (1 - w) - (T + w * P / (1 - w)) = (w * (T - P) - (T - R)) / (1 - w) := by
    field_simp; ring
  rw [e]
  constructor
  · intro h
    have := (div_nonneg_iff.mp h)
    rcases this with ⟨ha, _⟩ | ⟨_, hb⟩
    · linarith
    · linarith
  · intro h
    exact div_nonneg (by linarith) h1.le

/-- **Φ does not change the threshold:** multiplying all payoffs by `m ≠ 0` leaves
`(T − R) ÷ (T − P)` unchanged… -/
theorem threshold_invariant {T R P m : ℝ} (hm : m ≠ 0) :
    (m * T - m * R) / (m * T - m * P) = (T - R) / (T - P) := by
  rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hm]

/-- … but it multiplies the absolute gain from cooperation by `m`. -/
theorem cooperation_gain_amplified (T R P w m : ℝ) :
    (m * R) / (1 - w) - (m * T + w * (m * P) / (1 - w)) =
      m * (R / (1 - w) - (T + w * P / (1 - w))) := by
  ring

/-- The essay's matrix (T = 500, R = 300, P = 0): threshold `w ≥ 0.40`. -/
theorem threshold_040 : ((500 : ℝ) - 300) / (500 - 0) = 0.40 := by norm_num

/-- **Stag hunt:** hunting the stag (payoff `S` if the partner cooperates, which happens
with probability `p`) beats the hare (`H`) if `p > H ÷ S`; with Φ > 1 the absolute
advantage grows. In the text, `p > 200/800 = 25%`. -/
theorem stag_hunt {Sc H p m : ℝ} (hS : 0 < Sc) (hp : H / Sc < p) (hm : 1 < m) :
    H * m < p * (Sc * m) ∧ p * Sc - H < p * (Sc * m) - H * m := by
  have h : H < p * Sc := by rwa [div_lt_iff₀ hS] at hp
  constructor <;> nlinarith

theorem stag_threshold : (200 : ℝ) / 800 = 0.25 := by norm_num

/-- **Hawk–dove:** if fighting costs more than winning yields (`V < C`) and sharing in
peace is positive, the dove beats the hawk, and Φ widens the margin. -/
theorem hawk_dove {Dp V C m : ℝ} (hD : 0 < Dp) (hVC : V < C) (hm : 1 < m) :
    0.5 * (V * m) + 0.5 * (-C * m) < 0.5 * (Dp * m) ∧
    0.5 * Dp - (0.5 * V - 0.5 * C) <
      0.5 * (Dp * m) - (0.5 * (V * m) + 0.5 * (-C * m)) := by
  constructor <;> nlinarith

/-- **Anonymous public goods:** with a multiplication factor `k < n`, whoever does not
contribute ends up with more (which is why selfishness wins when no one is watching). -/
theorem public_goods_anonymous {c others k n : ℝ} (hc : 0 < c) (hn : 0 < n) (hk : k < n) :
    (others + k * c) / n - c < others / n := by
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  nlinarith

/-- **The prosperity mechanism (§5.3):** if everyone contributes `c` and the fund is
multiplied by `k > 1` and shared among the `n` players, each ends up with more than they
started with; if no one contributes, no one gains. -/
theorem public_goods_all_contribute {c k n : ℝ} (hc : 0 < c) (hn : 0 < n) (hk : 1 < k) :
    c < k * (n * c) / n ∧ k * (n * 0) / n = 0 := by
  constructor
  · rw [mul_comm n c, ← mul_assoc, mul_div_assoc, div_self hn.ne', mul_one]; nlinarith
  · simp

end AppendixA
