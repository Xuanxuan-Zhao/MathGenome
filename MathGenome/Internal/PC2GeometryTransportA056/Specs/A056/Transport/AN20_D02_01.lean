import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInverseTransport
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTransportJacobian

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

/-- Displacement at time t for any optimal endpoint coupling. -/
def inverseInterpolation : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (μ ν : Pp (E d) 2 (by norm_num))
    {w v : E d → ℝ≥0∞}, AEMeasurable w volume → volume.withDensity w = μ.law →
    AEMeasurable v volume → volume.withDensity v = ν.law →
    ∀ {π : ProbabilityMeasure (E d × E d)}, IsPowerOptimal μ ν π →
    ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
    let a := 1 - (t : ℝ)
    let b := (t : ℝ)
    let m : Measure (E d) := interpolationLaw π t
    m ≪ volume ∧
    ∃ (r : E d → ℝ≥0∞) (S T : E d → E d),
      Measurable r ∧ volume.withDensity r = m ∧
      LipschitzWith (Real.toNNReal (1 / a)) S ∧ LipschitzWith (Real.toNNReal (1 / b)) T ∧
      (∀ p ∈ (π : Measure (E d × E d)).support,
        S (interpolatePoint b p) = p.1 ∧ T (interpolatePoint b p) = p.2) ∧
      (∀ z, a • S z + b • T z = z) ∧ m.map S = μ.law ∧ m.map T = ν.law ∧
      (∀ᵐ z ∂volume, DifferentiableAt ℝ S z ∧ DifferentiableAt ℝ T z ∧
        (fderiv ℝ S z).IsPositive ∧ (fderiv ℝ T z).IsPositive ∧
        a • fderiv ℝ S z + b • fderiv ℝ T z = ContinuousLinearMap.id ℝ (E d)) ∧
      ∀ᵐ z ∂m, 0 < r z ∧ r z < ∞ ∧ 0 < w (S z) ∧ w (S z) < ∞ ∧
        0 < v (T z) ∧ v (T z) < ∞ ∧
        r z = w (S z) * ENNReal.ofReal (LinearMap.det (fderiv ℝ S z).toLinearMap) ∧
        r z = v (T z) * ENNReal.ofReal (LinearMap.det (fderiv ℝ T z).toLinearMap) ∧
        a * (w (S z)).toReal ^ (-(1 / (d : ℝ))) +
          b * (v (T z)).toReal ^ (-(1 / (d : ℝ))) ≤ (r z).toReal ^ (-(1 / (d : ℝ)))

end A056.OT.Spec
