import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSphere

namespace IndexGeometry.TOP08.TestOldExterior
open SideMorse TestSphere
universe u

def exteriorType : Prop :=
  ∀ {d r : ℕ} {C : Region.{u} d} {H : Height C} (W : Window H 1 (r+1)),
    6 ≤ d+1 → ConnectedEnds C → IncomingIso C →
    ∀ F ∈ W.faces,
      let O : Set C.A.X := {x | ∃ y, W.lower (C.lo x) y}
      PathConnectedSpace O ∧ ∀ x : O, Function.Surjective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(O,C.A.X)) x)

end IndexGeometry.TOP08.TestOldExterior
