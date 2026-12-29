import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RademacherPart
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.LinearSlices

namespace A056.LipschitzJacobiansSpec

/-- Theorem 2.1. The image identity holds even for arbitrary source sets.
The slice formula includes completed measurability and uses extended
nonnegative multiplication, so the constant zero integrates to zero
even on a set of infinite volume. -/
def statement : Prop :=
  RademacherPartSpec.rademacherPart ∧
  GramSpec.image ∧
  GramSpec.nullRange ∧
  LinearSlicesSpec.formula ∧
  ∀ {d : ℕ} (A : E d →L[ℝ] E d),
    columnJacobian A = rowJacobian A ∧ rowJacobian A = |A.toLinearMap.det|

end A056.LipschitzJacobiansSpec
