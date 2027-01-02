import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Milnor

noncomputable section
namespace IndexGeometry.TOP05.MilnorExpansionSpec
open UniversalHomologySpec EMRepresentSpec OddPowerSpec MilnorSpec SteenrodBasisSpec

/-- One coefficient vector works simultaneously in every input degree. -/
def Expansion {p : ℕ} (ι : Family.{0}) (A : ∀ n, Action p n) : Prop :=
  ∀ W : Word, (p = 2 → 0 ∉ W) →
    ∃ a : CoefficientsAt p (weight p W),
      (∀ n, act (A n) (ι (ZMod p) n) W =
        a.sum fun v r => r.val • stableValue (A n) (ι (ZMod p) n) v) ∧
      (∀ v, admissible p W → a v = if v.val = W then 1 else 0) ∧
      (∀ k v, v.val = tower p k → a v = if W = tower p k then 1 else 0) ∧
      (p ≠ 2 → ∀ k v, v.val = tower p k ++ [0] →
        a v = if W = tower p k ++ [0] then 1 else 0)

def result : Prop :=
  ∀ ι : Family.{0}, Normalized ι → Represents ι → SuspensionLaw ι → Products ι →
    (∀ S : SteenrodSpec.Squares, Expansion ι (squares S)) ∧
    ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
        Expansion ι (fun n => powers P B n hp)

end IndexGeometry.TOP05.MilnorExpansionSpec
