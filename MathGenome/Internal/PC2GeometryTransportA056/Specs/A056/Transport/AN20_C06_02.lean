import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHamiltonJacobi
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHopfBounds

open MeasureTheory
open scoped BoundedContinuousFunction NNReal
namespace A056.OT.Spec

def quadraticDual : Prop :=
  ∀ {n : ℕ} (μ ν : Pp (E n) 2 (by norm_num)) {r : ℝ}, 0 < r →
    Wp μ ν ^ 2 / (2 * r) =
      sSup {a : ℝ | ∃ (f : E n →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f ∧
        a = (∫ x, hopfLax r f x ∂(ν.law : Measure (E n))) -
          ∫ z, f z ∂(μ.law : Measure (E n))}

def hopfLaxTest : Prop :=
  OTHopfLaxSpec.zero ∧ OTHopfLaxSpec.positive ∧ OTHopfBoundsSpec.bounds ∧
  OTHopfBoundsSpec.add ∧ OTHopfBoundsSpec.spatial ∧ OTHopfBoundsSpec.temporal ∧
  OTHamiltonJacobiSpec.equation

end A056.OT.Spec
