import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Amenability

namespace IndexGeometry.AN10.AbelianVectors.Spec
open MeasureTheory
universe u
local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

def reiterTwo : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : Haar.Spec.LeftHaar μ),
    Amenability.Spec.ReiterTwo μ hμ

end IndexGeometry.AN10.AbelianVectors.Spec
