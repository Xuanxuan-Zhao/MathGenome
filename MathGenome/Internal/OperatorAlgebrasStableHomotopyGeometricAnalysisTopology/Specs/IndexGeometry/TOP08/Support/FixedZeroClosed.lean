import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZero

open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec P202.Cellular
namespace IndexGeometry.TOP08.FixedZeroClosedSpec
open NormalSpec NormalMapSpec FixedZeroSpec

def closedType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)]
    {n : ℕ} {A : Oriented X} (D : Stage n A) (g : Map D) (L : Model D (V (dim D))),
    (∀ x : V (dim D), Presents L x (g.val x)) →
    IsCompact {x : V (dim D) | Hit D (g.val x)} →
    ∃ R : FixedClosed n A, ∃ F : Regular g R, F.L = L

end IndexGeometry.TOP08.FixedZeroClosedSpec
