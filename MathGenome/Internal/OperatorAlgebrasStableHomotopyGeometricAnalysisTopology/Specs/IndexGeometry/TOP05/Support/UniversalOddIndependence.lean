import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddStep

namespace IndexGeometry.TOP05.UniversalOddIndependenceSpec
open UniversalHomologySpec OddPowerSpec EMRepresentSpec

def independent : Prop :=
  ∀ (ι : Family.{0}), Represents ι →
  ∀ p : ℕ, Nat.Prime p → (hp : Odd p) →
  ∀ (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
  ∀ n : ℕ, 0 < n →
    let A := fun m => powers P B m (by rintro rfl; obtain ⟨k,hk⟩ := hp; omega)
    Free (A n) (ι (ZMod p) n) →
    ∀ d : ℕ, 2*n + 1 < d →
    ∀ c : Cups p (space p (n+1)), IsCup c →
      let v := monomialValue (d := d) c (A (n+1)) (ι (ZMod p) (n+1))
      Function.Injective (fun a : Monomial p (n+1) d →₀ ZMod p =>
        a.sum fun i r => r.val • v i)

end IndexGeometry.TOP05.UniversalOddIndependenceSpec
