import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RectifiableData
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Metric Filter
open scoped ENNReal Topology

namespace A056.FlatBlowupSpec

def flatBlowup : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {S : Set (E n)},
    NullMeasurableSet S (H m) → CountablyRectifiable m S →
    IsLocallyFiniteMeasure ((H m).restrict S) →
    ∃ T : E n → G n m, Measurable T ∧
      (∀ᵐ x ∂(H m).restrict S,
        tendstoOnCompactTests (blowUp m ((H m).restrict S) x) (𝓝[>] 0)
          ((H m).restrict (planeSubspace (T x) : Set (E n))) ∧
        hasSetDensity m S x 1 ∧
        (∀ a : ℝ, 0 < a →
          Tendsto (fun r => (ENNReal.ofReal r ^ m)⁻¹ *
            H m ((S ∩ ball x r) \ X x (T x) a)) (𝓝[>] 0) (𝓝 0)) ∧
        HasApproxTangent S x (T x) ∧
        ∀ Q : G n m, HasApproxTangent S x Q → Q = T x) ∧
      ∀ w : E n → ℝ, (∀ᵐ x ∂(H m).restrict S, 0 ≤ w x) →
        LocallyIntegrable w ((H m).restrict S) →
        ∀ᵐ x ∂(H m).restrict S,
          tendstoOnCompactTests
            (blowUp m (((H m).restrict S).withDensity (fun y => ENNReal.ofReal (w y))) x)
            (𝓝[>] 0) (ENNReal.ofReal (w x) •
              (H m).restrict (planeSubspace (T x) : Set (E n)))

end A056.FlatBlowupSpec
