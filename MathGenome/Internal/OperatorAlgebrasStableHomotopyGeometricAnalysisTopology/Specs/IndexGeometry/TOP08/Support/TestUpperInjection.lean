import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TestSphere

namespace IndexGeometry.TOP08.TestSphere
open JointTopology HandleData MorseData SideMorse
universe u

def upperInjectionType : Prop :=
  ∀ {d r : ℕ} {C : Region.{u} d} {H : Height C} (W : Window H 1 (r+1)),
    6 ≤ d+1 → ConnectedEnds C → IncomingIso C →
    ∀ F ∈ W.faces, ∀ x : level H.h W.c,
      Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(level H.h W.c, C.W.X)) x)

end IndexGeometry.TOP08.TestSphere
