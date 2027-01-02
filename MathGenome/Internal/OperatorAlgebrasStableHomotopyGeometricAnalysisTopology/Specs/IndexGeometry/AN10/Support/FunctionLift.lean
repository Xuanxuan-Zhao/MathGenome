import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.MatrixNorm

namespace IndexGeometry.AN10.FunctionLift.Spec
open MatrixNorm.Spec (Mat)
universe u v w

/-- Zero preservation includes both endpoints of any interval. -/
def Lifts : Prop :=
  ∀ (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (π : A →⋆ₙₐ[ℂ] B), Function.Surjective π →
    ∀ (X : Type w) [MetricSpace X] [CompactSpace X] (f : X → B), Continuous f →
    ∃ g : X → A, Continuous g ∧ (∀ x, π (g x) = f x) ∧
      (∀ x, f x = 0 → g x = 0) ∧ (∀ x, IsSelfAdjoint (f x) → IsSelfAdjoint (g x))

def MatrixLifts : Prop :=
  ∀ (A : Type u) (B : Type v) [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (π : A →⋆ₙₐ[ℂ] B), Function.Surjective π →
    ∀ (n : ℕ) (X : Type w) [MetricSpace X] [CompactSpace X] (f : X → Mat n B), Continuous f →
    ∃ g : X → Mat n A, Continuous g ∧ (∀ x, CStarMatrix.mapₙₐ π (g x) = f x) ∧
      (∀ x, f x = 0 → g x = 0) ∧ (∀ x, IsSelfAdjoint (f x) → IsSelfAdjoint (g x))

end IndexGeometry.AN10.FunctionLift.Spec
