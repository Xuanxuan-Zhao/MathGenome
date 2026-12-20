import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ContinuousSeparation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ClosedOrder
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.UpperSeparation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LowerSeparation
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.ContinuousSeparation

open Specs.Geo0702.Causal.ContinuousSeparation

open private affine_length_eq_zero_of_null from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LowerSeparation

universe u

noncomputable def finiteTimeSeparation : FiniteTimeSeparationType.{u} :=
  @Specs.Geo0702.Causal.ContinuousSeparation.finiteTimeSeparation

theorem closedOrderAndContinuousSeparation : ClosedOrderAndContinuousSeparation.{u} := by
  intro n M _ S X hX
  obtain ⟨hfinite, hself, hmax⟩ := avez_seifert X hX
  refine ⟨ClosedOrder.causalRelationClosed X hX, ?_, ?_, ?_, ?_, ?_⟩
  · have hcontinuous : Continuous (fun pq : M × M =>
        (Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation X pq.1 pq.2).toReal) :=
      continuous_iff_lower_upperSemicontinuous.mpr
        ⟨lowerSemicontinuous_timeSeparation X hX, timeSeparation_upperSemicontinuous X hX⟩
    exact hcontinuous.subtype_mk _
  · intro p q
    exact ⟨hfinite p q, ENNReal.coe_toNNReal (hfinite p q).ne⟩
  · intro p q hunrelated
    change (timeSeparation X p q).toNNReal = 0
    rw [timeSeparation_eq_zero_of_not_causalReachable X p q hunrelated, ENNReal.toNNReal_zero]
  · intro p
    change (Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation X p p).toNNReal = 0
    rw [hself p, ENNReal.toNNReal_zero]
  · intro p q hrelated hnotChronological
    change (Specs.Geo0702.Causal.GlobalHyperbolicity.timeSeparation X p q).toNNReal = 0
    by_cases hpq : p = q
    · rw [hpq, hself q, ENNReal.toNNReal_zero]
    · obtain ⟨C, T, γ, _, hT, hgeo, _, _, _, _, hlength, _, hnull⟩ :=
        hmax p q hpq hrelated
      have hzero : Specs.Geo0702.Causal.Conventions.lorentzianLength
          X.metric.toPseudoMetric γ 0 T = 0 :=
        affine_length_eq_zero_of_null (X := X) hT hgeo (hnull hnotChronological)
      rw [← hlength, hzero, ENNReal.ofReal_zero, ENNReal.toNNReal_zero]

end Geo0702.Causal.ContinuousSeparation
