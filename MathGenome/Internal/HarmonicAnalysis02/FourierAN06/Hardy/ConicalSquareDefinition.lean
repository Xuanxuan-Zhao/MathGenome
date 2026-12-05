import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConicalSquareDefinition
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.RealHardyDefinitions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Conical square functions for upper half-space data and tempered distributions. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace FourierAN06.Hardy.ConicalSquareDefinition

open RealHardyDefinitions

abbrev UpperHalfSpace := Specs.FourierAN06.Hardy.ConicalSquareDefinition.UpperHalfSpace
abbrev scaleVolume := Specs.FourierAN06.Hardy.ConicalSquareDefinition.scaleVolume
abbrev scaleMeasure := Specs.FourierAN06.Hardy.ConicalSquareDefinition.scaleMeasure
abbrev cone := @Specs.FourierAN06.Hardy.ConicalSquareDefinition.cone
abbrev coneSquare := @Specs.FourierAN06.Hardy.ConicalSquareDefinition.coneSquare
abbrev conicalSquare := @Specs.FourierAN06.Hardy.ConicalSquareDefinition.conicalSquare
abbrev Q := @Specs.FourierAN06.Hardy.ConicalSquareDefinition.Q
abbrev squareFunction := @Specs.FourierAN06.Hardy.ConicalSquareDefinition.squareFunction

instance scaleVolume_sigmaFinite : SigmaFinite scaleVolume := by
  have hmap : scaleVolume.map (Subtype.val : Scale → ℝ) =
      (volume : Measure ℝ).restrict (Set.Ioi 0) :=
    map_comap_subtype_coe measurableSet_Ioi (volume : Measure ℝ)
  refine SigmaFinite.of_map scaleVolume measurable_subtype_coe.aemeasurable ?_
  rw [hmap]
  infer_instance

instance scaleMeasure_sigmaFinite (k : ℕ) : SigmaFinite (scaleMeasure k) := by
  change SigmaFinite (scaleVolume.withDensity (fun t : Scale => ENNReal.ofReal ((t.val ^ k)⁻¹)))
  infer_instance

theorem isOpen_cone {d : ℕ} (x : Euclidean d) : IsOpen (cone x) :=
  isOpen_lt (continuous_fst.dist continuous_const) (continuous_subtype_val.comp continuous_snd)

@[simp]
theorem conicalSquare_sq {d : ℕ} (F : UpperHalfSpace d → ℂ) (x : Euclidean d) :
    conicalSquare F x ^ (2 : ℕ) = coneSquare F x := by
  change (coneSquare F x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = coneSquare F x
  rw [← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num), ENNReal.rpow_one]

theorem coneSquare_iterated {d : ℕ} (F : UpperHalfSpace d → ℂ) (hF : Measurable F)
    (x : Euclidean d) :
    coneSquare F x =
      ∫⁻ t : Scale, (∫⁻ y in Metric.ball x t.val, ‖F (y, t)‖ₑ ^ (2 : ℕ) ∂volume)
        ∂(scaleMeasure (d + 1)) := by
  change (∫⁻ z in cone x, ‖F z‖ₑ ^ (2 : ℕ) ∂((volume : Measure (Euclidean d)).prod
    (scaleMeasure (d + 1)))) = _
  rw [← lintegral_indicator (isOpen_cone x).measurableSet,
    lintegral_prod_symm' _ ((hF.enorm.pow_const 2).indicator (isOpen_cone x).measurableSet)]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
  rfl

theorem measurable_conicalSquare {d : ℕ} (F : UpperHalfSpace d → ℂ) (hF : Measurable F) :
    Measurable (conicalSquare F) := by
  let region : Set (Euclidean d × UpperHalfSpace d) := {z | dist z.2.1 z.1 < z.2.2.val}
  have hregion : MeasurableSet region :=
    (isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst)
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).measurableSet
  let g : Euclidean d × UpperHalfSpace d → ℝ≥0∞ :=
    region.indicator (fun z => ‖F z.2‖ₑ ^ (2 : ℕ))
  have hg : Measurable g := ((hF.enorm.pow_const 2).comp measurable_snd).indicator hregion
  have hIntegral (x : Euclidean d) :
      (∫⁻ z, g (x, z) ∂((volume : Measure (Euclidean d)).prod (scaleMeasure (d + 1)))) =
        coneSquare F x := lintegral_indicator (isOpen_cone x).measurableSet _
  have hSquare := hg.lintegral_prod_right' (ν := (volume : Measure (Euclidean d)).prod
    (scaleMeasure (d + 1)))
  change Measurable (fun x => coneSquare F x ^ (1 / 2 : ℝ))
  simp_rw [hIntegral] at hSquare
  exact ENNReal.continuous_rpow_const.measurable.comp hSquare

end FourierAN06.Hardy.ConicalSquareDefinition
