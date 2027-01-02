import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Amenability

namespace IndexGeometry.AN10.Reiter.Spec
open MeasureTheory Haar.Spec Amenability.Spec
universe u
local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

def equivalences : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ),
    (Amenable G ↔ ReiterOne μ hμ) ∧ (ReiterOne μ hμ ↔ ReiterTwo μ hμ)

end IndexGeometry.AN10.Reiter.Spec
