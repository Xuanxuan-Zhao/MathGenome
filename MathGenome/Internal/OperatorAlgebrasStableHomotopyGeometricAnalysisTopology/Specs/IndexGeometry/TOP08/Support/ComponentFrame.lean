import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DeckChains

namespace IndexGeometry.TOP08.ComponentFrameSpec
open P202.Cellular DeckSpec KTheoryFoundations.CoverHomologySpec KTheoryFoundations.EquivariantPrismChainsSpec

def existsFrame : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CWStructure X] [Finite (Σ n, Cell X n)]
    (b : X) (A : Subcomplex X), (connectedComponent b)ᶜ ⊆ A.carrier →
    ∃ (_ : CWStructure (IdSpace b)) (ω : ∀ n, DiskOrientation.{0} n)
      (l : Choices (ContinuousMap.id X) b A),
      Nonempty (Frame (ContinuousMap.id X) b A ω l)

end IndexGeometry.TOP08.ComponentFrameSpec
