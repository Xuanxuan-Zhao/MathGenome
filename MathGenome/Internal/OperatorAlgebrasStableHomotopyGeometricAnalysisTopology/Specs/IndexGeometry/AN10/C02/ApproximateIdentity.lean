import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.C02.Spec
universe u

/-- AN-10, Proposition 2.6, including the whole ideal. -/
def IdealsAndApproximateIdentities : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] (I : Star.Spec.ClosedTwoSidedIdeal A),
    (∀ x : A, x ∈ I → star x ∈ I) ∧
    ∃ (ι : Type u) (_ : Preorder ι) (_ : Nonempty ι) (_ : IsDirectedOrder ι)
      (e : ι → A), Star.Spec.ApproximateUnitOn A ι (I : Set A) e

end IndexGeometry.AN10.C02.Spec
