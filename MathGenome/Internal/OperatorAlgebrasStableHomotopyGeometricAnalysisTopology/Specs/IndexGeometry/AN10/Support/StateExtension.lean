import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States
import Mathlib.Algebra.Star.Subalgebra

namespace IndexGeometry.AN10.StateExtension.Spec
universe u

def NormOnePositive : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (f : A →L[ℂ] ℂ),
    ‖f‖ = 1 → f 1 = 1 → C03.States.Spec.IsPositiveFunctional A f

/-- The common unit belongs to B by construction. Closedness is unnecessary. -/
def ExtendToState : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] (B : StarSubalgebra ℂ A) (f : B →L[ℂ] ℂ),
    ‖f‖ = 1 → f 1 = 1 →
    ∃ F : A →L[ℂ] ℂ, C03.States.Spec.IsState A F ∧ F 1 = 1 ∧ ∀ b : B, F b = f b

end IndexGeometry.AN10.StateExtension.Spec
