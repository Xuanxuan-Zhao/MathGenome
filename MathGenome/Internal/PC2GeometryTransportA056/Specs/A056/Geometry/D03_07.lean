import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeData
import Mathlib.Data.Set.Card

namespace A056.Geometry.D03_07Spec
open GLattice

def pick : Prop :=
  ∀ Q : Set (E 2), IsPolytope Q → (interior Q).Nonempty →
    Q.extremePoints ℝ ⊆ integerGrid →
    (euclideanVolume 2 Q).toReal =
      ((interior Q ∩ integerGrid).ncard : ℝ) +
      ((frontier Q ∩ integerGrid).ncard : ℝ) / 2 - 1

end A056.Geometry.D03_07Spec
