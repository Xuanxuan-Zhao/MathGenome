import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddStep

namespace IndexGeometry.TOP05.UniversalOddUpperBoundSpec
open UniversalHomologySpec OddPowerSpec EMRepresentSpec

def upperBound : Prop :=
  ∀ (ι : Family.{0}), Represents ι →
  ∀ p : ℕ, Nat.Prime p → (hp : Odd p) →
  ∀ (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
  ∀ n : ℕ, 0 < n →
    let A := fun m => powers P B m (by rintro rfl; obtain ⟨k,hk⟩ := hp; omega)
    Free (A n) (ι (ZMod p) n) →
    ∀ d : ℕ, 2*n+1 < d →
      let C := Monomial p (n+1) d →₀ ZMod p
      let G := UniversalHomologySpec.Group p (n+1) d
      (∀ y : G, p • y = 0) ∧ Finite C ∧ Nonempty (G ↪ C)

end IndexGeometry.TOP05.UniversalOddUpperBoundSpec
