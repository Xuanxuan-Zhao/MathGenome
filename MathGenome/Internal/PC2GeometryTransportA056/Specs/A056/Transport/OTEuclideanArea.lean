import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal

namespace A056.OTEuclideanAreaSpec

def changeOfVariables : Prop :=
  ∀ {n : ℕ} {U A : Set (E n)} {G : E n → E n},
    IsOpen U → LocallyLipschitzOn U G → A ⊆ U → MeasurableSet A → InjOn G A →
    NullMeasurableSet (G '' A) (euclideanVolume n) ∧
    ∀ {w : E n → ℝ≥0∞}, Measurable w →
      (∫⁻ y in G '' A, w y ∂euclideanVolume n) =
        ∫⁻ x in A, w (G x) * ENNReal.ofReal |LinearMap.det (fderiv ℝ G x).toLinearMap|
          ∂euclideanVolume n

end A056.OTEuclideanAreaSpec
