import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Field.Rat

namespace Specs.JointGeometry.GEO03

/-- Cancellation of a common nondegenerate summand of rational quadratic spaces. -/
def cancellationSpec : Prop :=
  ∀ {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (QU : QuadraticForm ℚ U) (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W),
    QU.Nondegenerate → QV.Nondegenerate → QW.Nondegenerate →
      (QU.prod QW).Equivalent (QV.prod QW) → QU.Equivalent QV

end Specs.JointGeometry.GEO03
