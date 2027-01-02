import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Reiter

namespace IndexGeometry.AN10.D02.Spec
universe u

/-- The three equivalent conditions for a general group, together with
amenability of every locally compact Hausdorff abelian group. -/
def reiter : Prop :=
  Reiter.Spec.equivalences.{u} ∧
    ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G], Amenability.Spec.Amenable G

end IndexGeometry.AN10.D02.Spec
