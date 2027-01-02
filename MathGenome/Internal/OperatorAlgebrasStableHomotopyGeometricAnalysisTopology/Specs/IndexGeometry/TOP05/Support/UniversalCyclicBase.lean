import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalHomology

namespace IndexGeometry.TOP05.UniversalCyclicBaseSpec
open EMRepresentSpec OddPowerSpec UniversalHomologySpec

def cyclicBasis : Prop :=
  ∀ (ι : Family.{0}), Represents ι →
    (∀ (S : SteenrodSpec.Squares) (d : ℕ), 2 < d →
      ∀ c : Cups 2 (space 2 1), IsCup c →
        BasisAt (monomialValue (d := d) c (squares S 1) (ι (ZMod 2) 1))) ∧
    ∀ (p : ℕ), Nat.Prime p → (hp : Odd p) →
      ∀ (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
      ∀ d : ℕ, 2 < d → ∀ c : Cups p (space p 1), IsCup c →
        BasisAt (monomialValue (d := d) c
          (powers P B 1 (by rintro rfl; obtain ⟨k,h⟩ := hp; omega)) (ι (ZMod p) 1))

end IndexGeometry.TOP05.UniversalCyclicBaseSpec
