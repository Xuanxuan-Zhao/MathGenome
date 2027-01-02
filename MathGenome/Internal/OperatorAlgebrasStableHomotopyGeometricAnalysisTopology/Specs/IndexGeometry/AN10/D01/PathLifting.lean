import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FunctionLift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StableData

namespace IndexGeometry.AN10.D01.PathLifting.Spec
open StableData.Spec
universe u v w

def ContinuousLifts : Prop := FunctionLift.Spec.Lifts.{u,v,w}

def UnitaryPaths : Prop :=
  ∀ (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (π : A →⋆ₙₐ[ℂ] B), Function.Surjective π →
    ∀ (n : ℕ) (f : unitInterval → AugMat B n), Continuous f →
    (∀ t, RelativeUnitary B (f t)) →
    ∀ a : AugMat A n, RelativeUnitary A a →
    amplify (Unitization.starMap π) a = f 0 →
    ∃ g : unitInterval → AugMat A n, Continuous g ∧ g 0 = a ∧
      (∀ t, RelativeUnitary A (g t)) ∧ ∀ t, amplify (Unitization.starMap π) (g t) = f t

end IndexGeometry.AN10.D01.PathLifting.Spec
