import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open MeasureTheory Metric
open scoped ENNReal

namespace A056.PerimeterBallGlueSpec

def statement : Prop :=
  ∀ {m : ℕ} {U s G : Set (E (m+1))}, MinimizesPerimeter U s →
    NullMeasurableSet G (euclideanVolume (m+1)) → IsBVLoc U (characteristic G) →
    ∀ z : E (m+1), ∀ᵐ r : ℝ ∂volume, 0 < r → closedBall z r ⊆ U →
      perimeter s (ball z r) ≤ perimeter G (ball z r) +
        ∫⁻ x in sphere z r, ENNReal.ofReal |characteristic s x - characteristic G x| ∂H (m : ℝ)

end A056.PerimeterBallGlueSpec
