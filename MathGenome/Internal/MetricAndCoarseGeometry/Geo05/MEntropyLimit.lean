import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MContinuousTests
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTangentBounds
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropyLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Filter Set
open scoped Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private abbrev PositiveTest (X : Type u) [TopologicalSpace X] :=
  {h : C(X, ℝ) // ∀ x, 0 < h x}

private theorem positiveTest_admissible (μ : ProbabilityMeasure X) (h : PositiveTest X) :
    IsEntropyTest (h.val : X → ℝ) := by
  let := μ.nonempty
  obtain ⟨x, _, hx⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty h.val.continuous.continuousOn
  obtain ⟨y, _, hy⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty h.val.continuous.continuousOn
  exact ⟨h.val.continuous.measurable, h.val x, h.val y, h.prop x, hx (mem_univ y),
    fun z ↦ ⟨hx (mem_univ z), hy (mem_univ z)⟩⟩

private theorem continuous_test_rpow {Y : Type u} [TopologicalSpace Y]
    (h : PositiveTest Y) (q : ℝ) :
    Continuous (fun x ↦ h.val x ^ q) :=
  continuous_iff_continuousAt.2 fun x ↦
    (Real.continuousAt_rpow_const _ _ (.inl (h.prop x).ne')).comp h.val.continuous.continuousAt

private theorem test_values_bddBelow (p : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (μ m : ProbabilityMeasure X) :
    BddBelow (range fun h : PositiveTest X ↦ powerEntropyTest p (h.val : X → ℝ)
      (μ : Measure X) m) :=
  ⟨powerEntropy p (μ : Measure X) m, fun _ ⟨h, he⟩ ↦ he ▸
    powerEntropy_le_test μ m p hp hp₁ _ (positiveTest_admissible μ h)⟩

private theorem exists_positiveTest_lt (p : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (μ m : ProbabilityMeasure X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : PositiveTest X,
      powerEntropyTest p (h.val : X → ℝ) (μ : Measure X) m <
        powerEntropy p (μ : Measure X) m + δ := by
  obtain ⟨A, hA, hmA, hsA⟩ := entropySingularPart_carrier (μ : Measure X) m
  let ε : ℝ := (δ / 3) ^ p⁻¹
  have hε : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hεpow : ε ^ p = δ / 3 := by
    dsimp [ε]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp.ne', Real.rpow_one]
  let I := ∫ x, entropyDensity (μ : Measure X) m x ∂(m : Measure X)
  let S := (entropySingularPart (μ : Measure X) m Set.univ).toReal
  have ht : Tendsto (fun R : ℝ ↦ R ^ (p - 1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hp₁)
  have ht' : Tendsto (fun R : ℝ ↦ R ^ (p - 1) * (I + p * S)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht.mul_const (I + p * S)
  obtain ⟨R, hεR, hR⟩ :=
    ((eventually_ge_atTop ε).and (ht'.eventually (gt_mem_nhds (show 0 < δ / 3 by positivity)))).exists
  let h := clampedEntropyTest (μ : Measure X) m A ε R
  have herror := (clampedEntropyTest_error μ m p hp hp₁ A hA hmA hsA ε R hε hεR).2
  change powerEntropyTest p h (μ : Measure X) m - powerEntropy p (μ : Measure X) m ≤
    ε ^ p + R ^ (p - 1) * I + p * R ^ (p - 1) * S at herror
  have hclose : powerEntropyTest p h (μ : Measure X) m - powerEntropy p (μ : Measure X) m < δ / 3 + δ / 3 := by
    calc
      _ ≤ ε ^ p + R ^ (p - 1) * (I + p * S) := by
        convert herror using 1
        ring
      _ < δ / 3 + δ / 3 := by rw [hεpow]; exact add_lt_add_right hR _
  obtain ⟨hh, ε', R', hε', hε'R', hb⟩ :=
    isEntropyTest_clampedEntropyTest μ m A hA ε R hε hεR
  obtain ⟨g, hg, hgb, hdiff⟩ :=
    exists_continuous_powerEntropyTest_close μ m p hp hp₁ h ε' R' hh hε' hε'R' hb
      (δ / 3) (by positivity)
  refine ⟨⟨⟨g, hg⟩, fun x ↦ hε'.trans_le (hgb x).1⟩, ?_⟩
  change powerEntropyTest p g (μ : Measure X) m < powerEntropy p (μ : Measure X) m + δ
  linarith [(abs_lt.mp hdiff).2]

/-- The entropy is the infimum of the test values over positive continuous functions. -/
theorem powerEntropy_eq_iInf (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) (μ m : ProbabilityMeasure X) :
    powerEntropy p (μ : Measure X) m =
      ⨅ h : {h : C(X, ℝ) // ∀ x, 0 < h x},
        powerEntropyTest p (h.val : X → ℝ) (μ : Measure X) m := by
  let : Nonempty (PositiveTest X) := ⟨⟨ContinuousMap.const X 1, fun _ ↦ zero_lt_one⟩⟩
  apply le_antisymm
  · exact le_ciInf fun h ↦ powerEntropy_le_test μ m p hp hp₁ _ (positiveTest_admissible μ h)
  · rw [← forall_gt_iff_le]
    intro r hr
    obtain ⟨h, hh⟩ := exists_positiveTest_lt p hp hp₁ μ m (sub_pos.mpr hr)
    exact (ciInf_le (test_values_bddBelow p hp hp₁ μ m) h).trans_lt (by linarith)

/-- Power entropy is jointly upper semicontinuous in the narrow topology. -/
theorem upperSemicontinuous_powerEntropy (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    UpperSemicontinuous (fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
      powerEntropy p (q.1 : Measure X) q.2) := by
  simp_rw [powerEntropy_eq_iInf p hp hp₁]
  refine upperSemicontinuous_ciInf (fun q ↦ test_values_bddBelow p hp hp₁ q.1 q.2) fun h ↦ ?_
  let f₁ : C(X, ℝ) := ⟨_, continuous_test_rpow h (p - 1)⟩
  let f₂ : C(X, ℝ) := ⟨_, continuous_test_rpow h p⟩
  have h₁ := (ProbabilityMeasure.continuous_integral_continuousMap f₁).comp
    (continuous_fst : Continuous (Prod.fst : ProbabilityMeasure X × ProbabilityMeasure X → _))
  have h₂ := (ProbabilityMeasure.continuous_integral_continuousMap f₂).comp
    (continuous_snd : Continuous (Prod.snd : ProbabilityMeasure X × ProbabilityMeasure X → _))
  exact ((continuous_const.mul h₁).add (continuous_const.mul h₂)).upperSemicontinuous

/-- Joint narrow convergence bounds the entropy limsup by the limiting entropy. -/
theorem limsup_powerEntropy_le (p : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (μ m : ℕ → ProbabilityMeasure X) (μ₀ m₀ : ProbabilityMeasure X)
    (hμ : Tendsto μ atTop (𝓝 μ₀)) (hm : Tendsto m atTop (𝓝 m₀)) :
    limsup (fun n ↦ powerEntropy p (μ n : Measure X) (m n)) atTop ≤
      powerEntropy p (μ₀ : Measure X) m₀ := by
  have hq := hμ.prodMk_nhds hm
  have hsc := upperSemicontinuous_powerEntropy (X := X) p hp hp₁ (μ₀, m₀)
  have hc : IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ powerEntropy p (μ n : Measure X) (m n)) :=
    isCoboundedUnder_le_of_le atTop fun n ↦ integral_nonneg fun x ↦
      Real.rpow_nonneg (entropyDensity_nonneg (μ n : Measure X) (m n) x) _
  rw [← forall_gt_iff_le]
  intro r hr
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  exact (limsup_le_of_le hc ((hq.eventually (hsc s hs)).mono fun _ hx ↦ hx.le)).trans_lt hsr

/-- Mixing two probabilities in the first argument gives the concavity inequality. -/
theorem powerEntropy_concave (p : ℝ) (hp : 0 < p) (hp₁ : p < 1)
    (μ₀ μ₁ m : ProbabilityMeasure X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    a * powerEntropy p (μ₀ : Measure X) m + b * powerEntropy p (μ₁ : Measure X) m ≤
      powerEntropy p (ENNReal.ofReal a • (μ₀ : Measure X) +
        ENNReal.ofReal b • (μ₁ : Measure X)) m := by
  let ν : Measure X := ENNReal.ofReal a • (μ₀ : Measure X) +
    ENNReal.ofReal b • (μ₁ : Measure X)
  let : IsProbabilityMeasure ν := ⟨by
    simp [ν, ← ENNReal.ofReal_add ha hb, hab]⟩
  change _ ≤ powerEntropy p (ν.toProbabilityMeasure : Measure X) m
  rw [powerEntropy_eq_iInf p hp hp₁ ν.toProbabilityMeasure m]
  let : Nonempty (PositiveTest X) := ⟨⟨ContinuousMap.const X 1, fun _ ↦ zero_lt_one⟩⟩
  apply le_ciInf
  intro h
  let f : X → ℝ := fun x ↦ h.val x ^ (p - 1)
  have hcont : Continuous f := continuous_test_rpow h (p - 1)
  have hi (μ : ProbabilityMeasure X) : Integrable f (μ : Measure X) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmix : (∫ x, f x ∂ν) = a * (∫ x, f x ∂(μ₀ : Measure X)) +
      b * (∫ x, f x ∂(μ₁ : Measure X)) := by
    simp [ν, integral_add_measure ((hi μ₀).smul_measure ENNReal.ofReal_ne_top)
      ((hi μ₁).smul_measure ENNReal.ofReal_ne_top), ENNReal.toReal_ofReal, ha, hb, smul_eq_mul]
  calc
    _ ≤ a * powerEntropyTest p (h.val : X → ℝ) (μ₀ : Measure X) m +
        b * powerEntropyTest p (h.val : X → ℝ) (μ₁ : Measure X) m :=
      add_le_add
        (mul_le_mul_of_nonneg_left (powerEntropy_le_test μ₀ m p hp hp₁ _
          (positiveTest_admissible μ₀ h)) ha)
        (mul_le_mul_of_nonneg_left (powerEntropy_le_test μ₁ m p hp hp₁ _
          (positiveTest_admissible μ₁ h)) hb)
    _ = _ := by
      simp only [Measure.coe_toProbabilityMeasure, powerEntropyTest, Specs.Geo05.powerEntropyTest]
      change _ = p * (∫ x, f x ∂ν) + _
      rw [hmix]
      linear_combination ((1 - p) * (∫ x, h.val x ^ p ∂(m : Measure X))) * hab

end Geo05
