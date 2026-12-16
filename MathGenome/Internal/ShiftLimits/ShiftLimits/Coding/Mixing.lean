import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Mixing
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators

namespace ShiftLimits.Coding.Mixing

open OrdinaryV89
open OrdinaryV89.CodingModelSpec OrdinaryV89.CodingDrawsSpec
open OrdinaryV89.CodingHitsSpec OrdinaryV89.CodingMixingSpec
open ShiftLimits.Coding.MixingSpec

open private logHeight_atTop from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
open private markProbability_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingOverlap
open private average_bounds adaptive_bounds origin_bounded offOrigin_bounded marks_probability
  integral_weighted_prod from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMixing

theorem unbiasedWeights : MixingSpec.unbiasedWeightsStatement := by
  intro F hF C D hD hCD
  filter_upwards [CodingOverlap.unbiasedWeights F hF C D hD hCD] with H hun
  intro b d hb hd z
  simpa only [CodingHits.rowWeightSplit H C D b d z F _ hF] using hun b d hb hd z

private theorem probabilityBounds (D : ℝ) (hD : 1 < D) :
    ∀ᶠ H : ℕ in atTop, 0 < markProbability H D ∧ markProbability H D ≤ 1 := by
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1] with H hH
  exact markProbability_bounds hH (by linarith)

theorem preservesSampleMarginal : MixingSpec.preservesSampleMarginalStatement := by
  intro F hF C D hD hCD
  filter_upwards [unbiasedWeights F hF C D hD hCD, probabilityBounds D hD] with H hun hθ
  intro Ω _ P b d hb hd s hs
  let Q := P.toPrefixData
  let μ := CodingPosteriorSpec.scaledLaw Q b d
  let : IsProbabilityMeasure (Q.M CodingPosteriorSpec.unitCutoff) := Q.probability _
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (Q.measurable_D _).aemeasurable).2 inferInstance
  let := marks_probability (C := C) hθ.1 hθ.2
  let project : Ω × Marks H C → ProfiniteInt × Marks H C := fun t => (Q.z t.1, t.2)
  have hp : Measurable project :=
    (Q.measurable_z.comp measurable_fst).prodMk measurable_snd
  have hweight :=
    (((origin_bounded (C := C) b hθ.1 hθ.2).mul
      (offOrigin_bounded (C := C) b d F hθ.1 hθ.2)).comp hp)
  change (∫ t, s.indicator (fun _ => (1 : ℝ)) t.1 *
    (originWeight H C D b (Q.z t.1) t.2 * offOriginWeight H C D b d (Q.z t.1) F t.2)
    ∂μ.prod (marksLaw H C D)) = μ.real s
  calc
    _ = ∫ y, s.indicator (fun _ => (1 : ℝ)) y *
        (∫ w, originWeight H C D b (Q.z y) w * offOriginWeight H C D b d (Q.z y) F w
          ∂marksLaw H C D) ∂μ := by
      exact integral_weighted_prod (CodingMixing.Bounded.indicator s hs) hweight
    _ = _ := by
      simp_rw [fun y : Ω => (hun b d hb hd (Q.z y)).2, mul_one]
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

theorem weightMixing : MixingSpec.weightMixingStatement := by
  intro F hF C D hD hCD ε hε
  filter_upwards [CodingMixing.weightMixing F hF C D hD hCD ε hε, probabilityBounds D hD]
    with H hmix hθ
  intro Ω _ P b hb
  exact (abs_of_nonneg (integral_nonneg fun t => mul_nonneg
    (average_bounds hθ.1 hθ.2 t.2 _).1 (abs_nonneg _))).trans_le (hmix P b hb)

theorem adaptiveMixing : MixingSpec.adaptiveMixingStatement := by
  intro F hF h hh C D hD hCD ε hε
  filter_upwards [CodingMixing.adaptiveMixing F hF h hh C D hD hCD ε hε, probabilityBounds D hD]
    with H hmix hθ
  intro Ω _ P b hb
  exact (abs_of_nonneg (integral_nonneg fun t => mul_nonneg
    (average_bounds hθ.1 hθ.2 t.2 _).1 (adaptive_bounds hθ.1 hθ.2 h t).1.1)).trans_le
    (hmix P b hb)

theorem adaptiveSecondMoment : MixingSpec.adaptiveSecondMomentStatement :=
  CodingMixing.adaptiveSecondMoment

end ShiftLimits.Coding.Mixing
