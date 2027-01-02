import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernForms

namespace IndexGeometry.GEO12.ChernTransgression

def complexInvariantType : Prop :=
  ∀ (M : Manifold) (W : SmoothBundle M ℂ) (k : ℕ),
    ChernForms.Invariant (E := W) (fun D => Characteristic.chern D k) ∧
    ChernForms.Invariant (E := W) (fun D => Characteristic.chernCharacter D k)

end IndexGeometry.GEO12.ChernTransgression
