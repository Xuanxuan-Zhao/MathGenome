import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalHomology

namespace IndexGeometry.TOP05.UniversalSquareStepSpec
open UniversalHomologySpec EMRepresentSpec OddPowerSpec

def squareStep : Prop :=
  ∀ (ι : Family.{0}), Represents ι → ∀ (S : SteenrodSpec.Squares) (n : ℕ), 0 < n →
    Free (squares S n) (ι (ZMod 2) n) →
    ∀ d : ℕ, (n+1)+1 < d →
    ∀ c : Cups 2 (space 2 (n+1)), IsCup c →
      BasisAt (monomialValue (d := d) c (squares S (n+1)) (ι (ZMod 2) (n+1)))

end IndexGeometry.TOP05.UniversalSquareStepSpec
