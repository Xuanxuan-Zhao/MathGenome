import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States

namespace IndexGeometry.AN10.NormingState.Spec
universe u

/-- The norming state assertion of AN-10, Norming states and faithful GNS sum. -/
def exists_norming_state : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A), a ≠ 0 →
    ∃ φ : A →L[ℂ] ℂ, C03.States.Spec.IsState A φ ∧ φ (star a * a) = (‖a‖ : ℂ) ^ 2

end IndexGeometry.AN10.NormingState.Spec
