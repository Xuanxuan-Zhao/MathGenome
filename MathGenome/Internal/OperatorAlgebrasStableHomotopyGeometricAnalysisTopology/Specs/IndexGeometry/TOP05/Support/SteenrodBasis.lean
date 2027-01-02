import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ModOperations

noncomputable section
namespace IndexGeometry.TOP05.SteenrodBasisSpec
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ModOperationsSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev Ops (p j : ℕ) := {t : Values (ZMod p) (ZMod p) 0 j //
  RightStable (ZMod p) (ZMod p) 0 j t}

abbrev CoefficientsAt (p j : ℕ) := StableWord p j →₀ ZMod p

variable {p j : ℕ}

/-- Word evaluation on the right-oriented universal generator. The letters are
additive, so the orientation factor acts on the result of the whole word. -/
def coordinates (ι : Family.{0}) (A : ∀ n, Action p n) (a : CoefficientsAt p j)
    (n : ℕ) : Group p n (j+n) :=
  orient n • ProductSpec.regrade (Nat.add_comm n j)
    (a.sum fun w r => r.val • stableValue (A n) (ι (ZMod p) n) w)

/-- Pointwise coordinates of all stable operations, tested on the universal
classes in every degree. The input degree 0+n matches Values exactly. -/
def Basis (ι : Family.{0}) (A : ∀ n, Action p n) : Prop :=
  ∀ j, Finite (StableWord p j) ∧ Finite (Ops p j) ∧
    ∃ e : CoefficientsAt p j ≃ Ops p j,
      ∀ a n (h : Nonempty (Spaces.basedCells (K (ZMod p) (0+n)))),
        (e a).val n _ h (orient (0+n) • ι (ZMod p) (0+n)) =
          ProductSpec.regrade (show j+(0+n) = j+n by omega) (coordinates ι A a (0+n))

def result : Prop :=
  ∀ ι : Family.{0}, Represents ι → SuspensionLaw ι →
    (∀ S : SteenrodSpec.Squares, Basis ι (squares S)) ∧
    ∀ p : ℕ, Nat.Prime p → Odd p → ∀ (hp : p ≠ 2)
      (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
        Basis ι (fun n => powers P B n hp)

/-- Dimensions count the basis words, recorded explicitly in composition order. -/
def low : Prop :=
  (∀ w : StableWord 2 1, w.val = [1]) ∧
  (∀ w : StableWord 2 2, w.val = [2]) ∧
  (∀ w : StableWord 2 3, w.val = [3] ∨ w.val = [2,1]) ∧
  Nat.card (StableWord 2 1) = 1 ∧ Nat.card (StableWord 2 2) = 1 ∧
  Nat.card (StableWord 2 3) = 2

end IndexGeometry.TOP05.SteenrodBasisSpec
