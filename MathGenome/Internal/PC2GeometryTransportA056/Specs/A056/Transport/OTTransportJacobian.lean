import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTResolventDerivatives
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEuclideanArea
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped ENNReal NNReal
namespace A056.OT.Spec

/-- Apply once to each endpoint, on the same full set D of inverse transport. -/
def transportJacobian : Prop :=
  ∀ {d : ℕ} {m μ : Measure (E d)} [IsFiniteMeasure m] [IsFiniteMeasure μ]
    {r w : E d → ℝ≥0∞} {S : E d → E d} {K : ℝ≥0} {D : Set (E d)},
    AEMeasurable r volume → volume.withDensity r = m →
    AEMeasurable w volume → volume.withDensity w = μ →
    LipschitzWith K S → m.map S = μ →
    MeasurableSet D → (∀ᵐ z ∂m, z ∈ D) → InjOn S D →
    (∀ᵐ z ∂volume, (fderiv ℝ S z).IsPositive) →
    (∀ A ⊆ D, MeasurableSet A → m A = μ (S '' A)) ∧
    ∀ᵐ z ∂m, 0 < r z ∧ r z < ∞ ∧ 0 < w (S z) ∧ w (S z) < ∞ ∧
      let L := (fderiv ℝ S z).toLinearMap
      let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (L.toMatrix b b).PosDef ∧ 0 < LinearMap.det L ∧
      r z = w (S z) * ENNReal.ofReal (LinearMap.det L)

end A056.OT.Spec
