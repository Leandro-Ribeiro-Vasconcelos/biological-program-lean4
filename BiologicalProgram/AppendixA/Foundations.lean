import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Appendix A — §1 and §2: units, basic formulas and the Genetic Perpetuation Factor Φ

Correspondence with the text of Appendix A, *The Mathematics of the Biological Program*,
of *The Rise of Neophilosophy, Book III* (a synthesis of the essay *The Mathematics of Life:
The Biological Program and the Calculus of Goods and Bads*):

* §2.1 — formulas (1) to (5): `LD`, `LDV_good`, `LDV_threat`, `LDV_offspring`,
  `expectedValue`.
* §2.2 — the derivation of Φ as the sum over all future generations
  (`Φ_eq_sum_of_generations`), the table of contributions per generation,
  Φ increasing (`Φ_strictMonoOn`) and convex (`Φ_strictConvexOn`),
  the derivatives `∂Φ/∂q = Φ²` and `∂²Φ/∂q² = 2Φ³`, and the principle
  "an infinite 50% is greater than a finite 100%".
* §2.3 — the hierarchy of goods and bads in numbers.

Convention: everything that is *mathematics* appears as a theorem with no empirical
hypotheses; the numbers of the Appendix appear as checks (`norm_num`) of the formulas.
-/

namespace AppendixA

/-! ## §2.1 Units and basic formulas -/

/-- Formula (1): remaining life-days, `LD(x) = (E − x) × 365.25`. -/
noncomputable def LD (E x : ℝ) : ℝ := (E - x) * 365.25

/-- Formula (2): value of a good in life-days, `LDV = C ÷ (S × 24)`
(`C` = cost, `S` = hourly wage). -/
noncomputable def LDV_good (C S : ℝ) : ℝ := C / (S * 24)

/-- Formula (3): a threat with probability of death `R`, `LDV = −R × LD`. -/
noncomputable def LDV_threat (R ld : ℝ) : ℝ := -R * ld

/-- Formula (4): value of offspring, `LDV = LD_child × β × Φ`. -/
noncomputable def LDV_offspring (LDchild β Φv : ℝ) : ℝ := LDchild * β * Φv

/-- Formula (5): expected value `E[LDV] = Σ pᵢ × LDVᵢ` over `n` scenarios. -/
noncomputable def expectedValue {n : ℕ} (p v : Fin n → ℝ) : ℝ := ∑ i, p i * v i

/-- Justification of formula (2): `C/S` hours of work, `÷ 8` workdays,
`÷ 3` life-days (8 h are one third of a 24-hour day). -/
theorem LDV_good_eq_hours (C S : ℝ) : C / S / 8 / 3 = LDV_good C S := by
  unfold LDV_good; ring

/-- Example from §2.1: a R$60,000 car for someone earning R$30/h costs
2,000 hours = 250 workdays = 83.3 life-days. -/
theorem example_car :
    (60000 : ℝ) / 30 = 2000 ∧ (2000 : ℝ) / 8 = 250 ∧ LDV_good 60000 30 = 250 / 3 := by
  unfold LDV_good; norm_num

/-- Example from §2.1: a threat with a 10% chance of killing a 25-year-old (E = 70). -/
theorem example_threat : LDV_threat 0.10 (LD 70 25) = -1643.625 := by
  unfold LDV_threat LD; norm_num

/-! ## §2.2 The centerpiece: deriving Φ -/

/-- Ratio between successive generations, `q = (Pr × S × nₑ × δ) ÷ 2`.
(In §2.2 survival `S` is already folded into `Pr`: use `S = 1`;
in §5 it appears explicitly.) -/
noncomputable def genRatio (Pr S ne δ : ℝ) : ℝ := Pr * S * ne * δ / 2

/-- Genetic Perpetuation Factor in closed form, `Φ = 1 ÷ (1 − q)`. -/
noncomputable def Φ (q : ℝ) : ℝ := 1 / (1 - q)

/-- **Derivation of Φ.** If `0 ≤ q < 1`, the sum over all future generations
`1 + q + q² + q³ + …` converges and equals exactly `1 ÷ (1 − q)`. -/
theorem Φ_eq_sum_of_generations {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑' n : ℕ, q ^ n = Φ q := by
  rw [tsum_geometric_of_lt_one h0 h1, Φ, one_div]

/-- The sum over generations is indeed convergent when `0 ≤ q < 1`. -/
theorem generations_summable {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable (fun n : ℕ => q ^ n) :=
  summable_geometric_of_lt_one h0 h1

/-- The table of contributions in §2.2: child, grandchild, great-grandchild,
great-great-grandchild and "5th onward" (`q⁴ ÷ (1 − q)`) add up exactly to Φ. -/
theorem Φ_decomposition {q : ℝ} (hq : q ≠ 1) :
    Φ q = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 / (1 - q) := by
  have h : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  unfold Φ
  field_simp
  ring

/-- Φ is positive whenever the series converges (`q < 1`). -/
theorem Φ_pos {q : ℝ} (hq : q < 1) : 0 < Φ q := by
  unfold Φ
  exact one_div_pos.mpr (by linarith)

/-- `Φ ≥ 1` for `0 ≤ q < 1`: future generations never *decrease* the value. -/
theorem one_le_Φ {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 1 ≤ Φ q := by
  unfold Φ
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **Φ is strictly increasing** in `q` (convergence region `q < 1`). -/
theorem Φ_lt_Φ {q₁ q₂ : ℝ} (h2 : q₂ < 1) (h : q₁ < q₂) : Φ q₁ < Φ q₂ := by
  unfold Φ
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem Φ_le_Φ {q₁ q₂ : ℝ} (h2 : q₂ < 1) (h : q₁ ≤ q₂) : Φ q₁ ≤ Φ q₂ := by
  rcases h.lt_or_eq with h | h
  · exact (Φ_lt_Φ h2 h).le
  · rw [h]

theorem Φ_strictMonoOn : StrictMonoOn Φ (Set.Iio 1) :=
  fun _ _ _ hb hab => Φ_lt_Φ hb hab

/-- **Φ is strictly convex** in `q` on the region `q < 1`. -/
theorem Φ_strictConvexOn : StrictConvexOn ℝ (Set.Iio 1) Φ := by
  refine ⟨convex_Iio 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [Set.mem_Iio] at hx hy
  simp only [smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  have hu : 0 < 1 - x := by linarith
  have hv : 0 < 1 - y := by linarith
  have hw : 0 < 1 - (a * x + (1 - a) * y) := by nlinarith [mul_pos ha hu, mul_pos hb hv]
  have hsq : 0 < (x - y) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hxy)))
  have hu' := hu.ne'
  have hv' := hv.ne'
  have hw' := hw.ne'
  have key : a * Φ x + (1 - a) * Φ y - Φ (a * x + (1 - a) * y) =
      a * (1 - a) * (x - y) ^ 2 / ((1 - x) * (1 - y) * (1 - (a * x + (1 - a) * y))) := by
    unfold Φ
    field_simp
    ring
  have : 0 < a * (1 - a) * (x - y) ^ 2 / ((1 - x) * (1 - y) * (1 - (a * x + (1 - a) * y))) :=
    div_pos (mul_pos (mul_pos ha hb) hsq) (mul_pos (mul_pos hu hv) hw)
  linarith

/-- **Derivative of Φ (§5.2):** `∂Φ/∂q = 1 ÷ (1 − q)² = Φ²`. -/
theorem hasDerivAt_Φ {q : ℝ} (hq : q ≠ 1) : HasDerivAt Φ (Φ q ^ 2) q := by
  have h1 : (1 - q) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have h : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
    simpa using HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id q)
  have hf : Φ = fun x => (1 - x)⁻¹ := by funext x; simp [Φ]
  rw [hf]
  convert HasDerivAt.fun_inv h h1 using 1
  simp

theorem deriv_Φ {q : ℝ} (hq : q ≠ 1) : deriv Φ q = Φ q ^ 2 :=
  (hasDerivAt_Φ hq).deriv

/-- **Second derivative of Φ (§5.2):** `∂²Φ/∂q² = 2Φ³` (> 0: convexity). -/
theorem deriv2_Φ {q : ℝ} (hq : q ≠ 1) : deriv (deriv Φ) q = 2 * Φ q ^ 3 := by
  have hev : deriv Φ =ᶠ[nhds q] fun x => Φ x ^ 2 := by
    filter_upwards [eventually_ne_nhds hq] with x hx using deriv_Φ hx
  rw [hev.deriv_eq, (HasDerivAt.fun_pow (hasDerivAt_Φ hq) 2).deriv]
  norm_num
  ring

theorem deriv_Φ_pos {q : ℝ} (hq : q < 1) : 0 < deriv Φ q := by
  rw [deriv_Φ hq.ne]; exact pow_pos (Φ_pos hq) 2

theorem deriv2_Φ_pos {q : ℝ} (hq : q < 1) : 0 < deriv (deriv Φ) q := by
  rw [deriv2_Φ hq.ne]; exact mul_pos two_pos (pow_pos (Φ_pos hq) 3)

/-- `q` increases with the reproductive chance `Pr` (and, symmetrically, with `S`, `nₑ`, `δ`). -/
theorem genRatio_lt_genRatio_Pr {Pr₁ Pr₂ S ne δ : ℝ} (hS : 0 < S) (hne : 0 < ne) (hδ : 0 < δ)
    (h : Pr₁ < Pr₂) : genRatio Pr₁ S ne δ < genRatio Pr₂ S ne δ := by
  unfold genRatio
  have : 0 < S * ne * δ := mul_pos (mul_pos hS hne) hδ
  nlinarith

/-- **Φ is strictly convex in `Pr`** (small improvements in the children's reproductive
chance produce growing jumps in Φ): convexity of Φ composed with the linear map
`Pr ↦ q(Pr)`. -/
theorem Φ_convex_in_Pr {Pr₁ Pr₂ S ne δ t : ℝ} (hS : 0 < S) (hne : 0 < ne) (hδ : 0 < δ)
    (h1 : genRatio Pr₁ S ne δ < 1) (h2 : genRatio Pr₂ S ne δ < 1) (hPr : Pr₁ ≠ Pr₂)
    (ht0 : 0 < t) (ht1 : t < 1) :
    Φ (genRatio (t * Pr₁ + (1 - t) * Pr₂) S ne δ) <
      t * Φ (genRatio Pr₁ S ne δ) + (1 - t) * Φ (genRatio Pr₂ S ne δ) := by
  have hlin : genRatio (t * Pr₁ + (1 - t) * Pr₂) S ne δ =
      t * genRatio Pr₁ S ne δ + (1 - t) * genRatio Pr₂ S ne δ := by
    unfold genRatio; ring
  have hne' : genRatio Pr₁ S ne δ ≠ genRatio Pr₂ S ne δ := by
    intro h
    rcases lt_or_gt_of_ne hPr with h' | h'
    · exact (genRatio_lt_genRatio_Pr hS hne hδ h').ne h
    · exact (genRatio_lt_genRatio_Pr hS hne hδ h').ne' h
  rw [hlin]
  have := Φ_strictConvexOn.2 (Set.mem_Iio.mpr h1) (Set.mem_Iio.mpr h2) hne' ht0
    (by linarith : 0 < 1 - t) (by ring)
  simpa [smul_eq_mul] using this

/-! ### The numbers of §2.2 (Brazilian data: Pr = 0.80; nₑ = 2.0; δ = 0.95) -/

/-- `q = 0.76` and `Φ = 1 ÷ 0.24 = 25/6 ≈ 4.167`. -/
theorem Φ_brazil : genRatio 0.80 1 2.0 0.95 = 0.76 ∧ Φ 0.76 = 25 / 6 := by
  unfold genRatio Φ; norm_num

/-- The table of contributions per generation: 1; 0.760; 0.578; 0.439; 1.390. -/
theorem generation_table :
    (0.76 : ℝ) ^ 2 = 0.5776 ∧ (0.76 : ℝ) ^ 3 = 0.438976 ∧
    1.390 < (0.76 : ℝ) ^ 4 / (1 - 0.76) ∧ (0.76 : ℝ) ^ 4 / (1 - 0.76) < 1.391 ∧
    1 + 0.76 + (0.76 : ℝ) ^ 2 + 0.76 ^ 3 + 0.76 ^ 4 / (1 - 0.76) = 25 / 6 := by
  norm_num

/-- Φ as a function of `Pr` (with nₑ = 2, δ = 0.95):
Φ(0.60) ≈ 2.33; Φ(0.80) ≈ 4.17; Φ(0.90) ≈ 6.90; Φ(0.95) ≈ 10.26
(each value within 0.005 of the rounding used in the text). -/
theorem Φ_Pr_table :
    |Φ (genRatio 0.60 1 2 0.95) - 2.33| < 0.005 ∧
    |Φ (genRatio 0.80 1 2 0.95) - 4.17| < 0.005 ∧
    |Φ (genRatio 0.90 1 2 0.95) - 6.90| < 0.005 ∧
    |Φ (genRatio 0.95 1 2 0.95) - 10.26| < 0.005 := by
  unfold Φ genRatio
  norm_num [abs_lt]

/-- **"An infinite 50% is greater than a finite 100%" (§2.2).** With β = 0.5, the
gene-day value of a child exceeds the child's own life-days exactly when Φ > 2. -/
theorem infinite_half_beats_finite_whole {LDchild Φv : ℝ} (hLD : 0 < LDchild) :
    LDchild < LDV_offspring LDchild 0.5 Φv ↔ 2 < Φv := by
  unfold LDV_offspring
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- In Brazil, `β × Φ = 25/12 ≈ 2.08 > 1`. -/
theorem βΦ_brazil : (0.5 : ℝ) * Φ 0.76 = 25 / 12 ∧ (1 : ℝ) < 0.5 * Φ 0.76 := by
  unfold Φ; norm_num

/-! ## §2.3 The hierarchy of goods and bads in numbers (age 25, E = 70) -/

/-- With Φ = 4.17 (rounded, as in the text):
offspring 53,308 > one's own life 16,436 > car 83 > 0 > threat −1,644.

Remark: the text of §2.3 writes 16,442 for `(70 − 25) × 365.25`;
the exact value is 16,436.25 (a 0.04% difference, with no effect on the conclusions). -/
theorem hierarchy_numbers :
    LDV_offspring (LD 70 0) 0.5 4.17 = 53308.2375 ∧
    LD 70 25 = 16436.25 ∧
    LDV_threat 0.10 (LD 70 25) < 0 ∧
    0 < LDV_good 60000 30 ∧ LDV_good 60000 30 < LD 70 25 ∧
    LD 70 25 < LDV_offspring (LD 70 0) 0.5 4.17 ∧
    -- "3.2 times above one's own life"
    3.2 < LDV_offspring (LD 70 0) 0.5 4.17 / LD 70 25 := by
  unfold LDV_offspring LD LDV_threat LDV_good; norm_num

/-- Without Φ (β = 0.5 only) the order was reversed: one's own life (16,436) ranked
above a child (12,784). -/
theorem hierarchy_without_Φ : LDV_offspring (LD 70 0) 0.5 1 < LD 70 25 := by
  unfold LDV_offspring LD; norm_num

end AppendixA
