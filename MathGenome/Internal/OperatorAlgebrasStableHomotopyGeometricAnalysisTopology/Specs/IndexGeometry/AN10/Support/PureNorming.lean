import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C03.States

namespace IndexGeometry.AN10.PureNorming.Spec
universe u

/-- The pure norming state assertion of AN-10, Purity and irreducibility. -/
def exists_pure_norming_state : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (a : A), a ≠ 0 →
    ∃ φ : A →L[ℂ] ℂ, C03.States.Spec.IsPureState A φ ∧ φ (star a * a) = (‖a‖ : ℂ) ^ 2

end IndexGeometry.AN10.PureNorming.Spec
