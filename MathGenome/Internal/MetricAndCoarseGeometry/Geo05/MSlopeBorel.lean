import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCheeger
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Geo05

variable {X : Type*} [MetricSpace X]

/-- The pointwise slope is bounded by every global Lipschitz constant. -/
theorem lip_le_lipschitzConstant {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) (x : X) :
    lip f x ≤ (K : ℝ≥0∞) := by
  rw [lip, limsup_eq]
  apply sInf_le
  change ∀ᶠ y in 𝓝[≠] x, ENNReal.ofReal (|f y - f x| / dist x y) ≤ (K : ℝ≥0∞)
  exact Eventually.of_forall fun y => by
    by_cases h : y = x
    · simp [h]
    have hd : 0 < dist x y := dist_pos.mpr (Ne.symm h)
    have hratio : |f y - f x| / dist x y ≤ (K : ℝ) := by
      apply (div_le_iff₀ hd).2
      simpa only [Real.dist_eq, dist_comm x y] using hf.dist_le_mul y x
    exact (ENNReal.ofReal_le_ofReal hratio).trans_eq ENNReal.ofReal_coe_nnreal

/-- At an isolated point the punctured neighborhood filter is bottom. -/
theorem lip_eq_zero_of_isOpen_singleton (f : X → ℝ) (x : X)
    (hx : IsOpen ({x} : Set X)) : lip f x = 0 := by
  have hnot : x ∉ closure ({x}ᶜ : Set X) := by
    rw [hx.isClosed_compl.closure_eq]
    simp
  rw [lip, notMem_closure_iff_nhdsWithin_eq_bot.mp hnot, limsup_bot]
  rfl

private noncomputable def slopeRatio (f : X → ℝ) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (|f y - f x| / dist x y)

private lemma continuousOn_slopeRatio {f : X → ℝ} (hf : Continuous f) (x : X) :
    ContinuousOn (slopeRatio f x) ({x}ᶜ : Set X) := by
  apply ENNReal.continuous_ofReal.comp_continuousOn
  apply ((hf.sub continuous_const).abs.continuousOn).div
    (continuous_const.dist continuous_id).continuousOn
  intro y hy
  exact dist_ne_zero.mpr (Ne.symm hy)

open Classical in
private noncomputable def ballSlopeTerm (f : X → ℝ) (r : ℝ) (y x : X) : ℝ≥0∞ :=
  if dist y x < r ∧ y ≠ x then slopeRatio f x y else 0

-- Strict superlevel sets of the ratio in a punctured ball are open. Density
-- therefore detects every strict violation of an upper bound on that ball.
private lemma ballSlope_eq_iSup_dense {f : X → ℝ} (hf : Continuous f) {D : Set X}
    (hD : Dense D) (x : X) (r : ℝ) :
    (⨆ y ∈ Metric.ball x r ∩ ({x}ᶜ : Set X), slopeRatio f x y) =
      ⨆ y : D, ballSlopeTerm f r y x := by
  classical
  apply le_antisymm
  · refine iSup_le fun y => iSup_le fun hy => le_of_not_gt fun hgt => ?_
    let b := ⨆ z : D, ballSlopeTerm f r z x
    have hopen : IsOpen
        (Metric.ball x r ∩ (({x}ᶜ : Set X) ∩ slopeRatio f x ⁻¹' Ioi b)) :=
      Metric.isOpen_ball.inter
        ((continuousOn_slopeRatio hf x).isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi)
    obtain ⟨z, hzD, hzball, hzne, hzb⟩ :=
      hD.exists_mem_open hopen ⟨y, hy.1, hy.2, hgt⟩
    have hterm : ballSlopeTerm f r z x = slopeRatio f x z :=
      ite_eq_left ⟨hzball, hzne⟩
    have hzle : ballSlopeTerm f r z x ≤ b :=
      le_iSup (fun z : D => ballSlopeTerm f r z x) ⟨z, hzD⟩
    rw [hterm] at hzle
    exact (not_lt_of_ge hzle) hzb
  · refine iSup_le fun y => ?_
    by_cases hy : dist (y : X) x < r ∧ (y : X) ≠ x
    · rw [ballSlopeTerm, ite_eq_left hy]
      exact le_iSup_of_le (y : X) (le_iSup_of_le ⟨hy.1, hy.2⟩ le_rfl)
    · simp [ballSlopeTerm, hy]

private lemma measurable_ballSlopeTerm [MeasurableSpace X] [BorelSpace X] {f : X → ℝ}
    (hf : Continuous f) (r : ℝ) (y : X) : Measurable (ballSlopeTerm f r y) := by
  have hs : MeasurableSet {x : X | dist y x < r ∧ y ≠ x} :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet.inter
      (isOpen_ne_fun continuous_const continuous_id).measurableSet
  have hnum : Measurable (fun x => |f y - f x|) :=
    continuous_abs.measurable.comp (measurable_const.sub hf.measurable)
  have hratio : Measurable (fun x => slopeRatio f x y) :=
    (hnum.div (continuous_id.dist continuous_const).measurable).ennreal_ofReal
  classical
  exact hratio.piecewise hs measurable_const

/-- The pointwise slope of a real Lipschitz function on a compact metric space is Borel. -/
theorem lip_measurable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : RealLipschitz X) : Measurable (lip f.1) := by
  obtain ⟨K, hK⟩ := f.2
  obtain ⟨D, hcount, hD⟩ := TopologicalSpace.exists_countable_dense X
  let : Countable D := hcount.to_subtype
  have hrepr (x : X) : lip f.1 x = ⨅ n : ℕ, ⨆ y : D,
      ballSlopeTerm f.1 (1 / (↑n + 1)) y x := by
    have hb := nhdsWithin_hasBasis (Metric.nhds_basis_ball_inv_nat_succ (x := x))
      ({x}ᶜ : Set X)
    change limsup (slopeRatio f.1 x) (𝓝[≠] x) = _
    rw [hb.limsup_eq_iInf_iSup]
    simp only [iInf_true, ballSlope_eq_iSup_dense hK.continuous hD]
  rw [funext hrepr]
  exact Measurable.iInf fun n => Measurable.iSup fun y =>
    measurable_ballSlopeTerm hK.continuous _ y

/-- The squared slope, viewed as a real-valued function, is integrable. -/
theorem integrable_lip_sq [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] (f : RealLipschitz X) :
    Integrable (fun x => (lip f.1 x).toReal ^ 2) m := by
  obtain ⟨K, hK⟩ := f.2
  refine ⟨((lip_measurable f).ennreal_toReal.pow_const 2).aestronglyMeasurable, ?_⟩
  apply HasFiniteIntegral.of_bounded (C := (K : ℝ) ^ 2)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx : (lip f.1 x).toReal ≤ (K : ℝ) :=
      ENNReal.toReal_mono ENNReal.coe_ne_top (lip_le_lipschitzConstant hK x)
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hx 2

/-- The pre-relaxation Cheeger energy of a Lipschitz function is finite. -/
theorem lipschitzEnergy_lt_top [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (m : Measure X) [IsProbabilityMeasure m] (f : RealLipschitz X) :
    lipschitzEnergy m f < ⊤ := by
  obtain ⟨K, hK⟩ := f.2
  have hle : (∫⁻ x, lip f.1 x ^ 2 ∂m) ≤ ∫⁻ _ : X, (K : ℝ≥0∞) ^ 2 ∂m :=
    lintegral_mono fun x => pow_le_pow_left' (lip_le_lipschitzConstant hK x) 2
  rw [lintegral_const, measure_univ, mul_one] at hle
  have hfin : (∫⁻ x, lip f.1 x ^ 2 ∂m) < ⊤ :=
    lt_of_le_of_lt hle (by simp [← ENNReal.coe_pow])
  exact ENNReal.mul_lt_top (by simp) hfin

end Geo05
